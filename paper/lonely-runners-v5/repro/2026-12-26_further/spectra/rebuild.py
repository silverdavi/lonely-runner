"""Offline audit of the actual import closure, one source at a time."""
from pathlib import Path
import os,sys,re,hashlib,tempfile,subprocess

here=Path(__file__).resolve().parent
camp=here.parent.parent
root=Path(os.environ.get("MATHLIB_ROOT",camp.parent/"lean/Atlas")).resolve()
binpath=Path(os.environ.get("LEAN_BIN",Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0/bin"))
packages=sorted((root/".lake/packages").glob("*/.lake/build/lib/lean"))
assert any((p/"Mathlib").is_dir() for p in packages)
files={}
for folder in ["24_independent","26_independent","26_frontiers","26_breakthroughs","26_next"]:
    for p in (camp/("2026-12-"+folder)/"spectra").glob("*.lean"):
        assert p.stem not in files
        files[p.stem]=p
files["Earlier"]=None
files["Specification"]=here/"Specification.lean"
def run(tmp):
    path=[tmp,*packages]
    env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,path)),"LEAN_NUM_THREADS":"3"}
    def launch(exe,*args):
        proc=subprocess.run([binpath/exe,*args],cwd=tmp,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.returncode!=0 or re.search('warning:|error:|sorryAx',proc.stdout):
            print(proc.stdout,flush=True)
            sys.exit(f"rejected {args} with status {proc.returncode}")
        return proc.stdout
    version=launch("lean","--version").strip()
    assert 'version 4.36.0,' in version
    print(version,flush=True)
    done=set()
    def visit(name):
        if name in done:return
        assert name!="OrdinaryBridge"
        p=files[name]
        raw=p.read_bytes() if p else b'import Window\n'
        text=raw.decode()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|run_tac|run_cmd|implemented_by|extern|elab|macro|syntax|opaque|partial|initialize)\b',text),name
        imports=re.findall(r"^import ([\w.]+)\s*$",text,re.M)
        assert len(imports)==len(re.findall(r'^\s*import\b',text,re.M))
        for child in imports:
            if not child.startswith("Mathlib."):visit(child)
        (tmp/(name+".lean")).write_bytes(raw)
        print(hashlib.sha256(raw).hexdigest(),p.relative_to(camp) if p else "Earlier.lean (import Window)",flush=True)
        output=launch("lean","-j3","-o",name+".olean",name+".lean")
        if name in ("Resolution","Specification"):print(output,end="",flush=True)
        if name=="Resolution":
            for n in ("exclude_profiles","sharp","cutoff"):
                assert "'FixedCore.Third.Family."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in output
        if name=="Specification":
            for n in ("exclude","uniform","witness","extend","limit","pointwise"):
                assert "'Audit."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in output
        done.add(name)
    visit("Resolution")
    assert len(done)==54,len(done)
    print("Resolution checked from 53 original sources and one import line.",flush=True)
    if "--core" not in sys.argv:
        visit("Specification")
        print("Independent statement checked.",flush=True)
        if "--cross" in sys.argv:
            from crosscheck import crosscheck
            crosscheck(tmp)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--core",action="store_true",help="Compile just the original proof")
    mode.add_argument("--cross",action="store_true",help="Check the portable proof export too")
    parser.add_argument("--keep",action="store_true",help="Keep the temporary directory")
    args=parser.parse_args()
    if args.keep:
        tmp=Path(tempfile.mkdtemp(prefix="lrc-audit-"))
        print(tmp,file=sys.stderr,flush=True)
        run(tmp)
    else:
        with tempfile.TemporaryDirectory(prefix="lrc-audit-") as temp:
            run(Path(temp))

