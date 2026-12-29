"""Replay only required declarations, using both Nanoda and the Lean kernel."""
import subprocess,re,json,os,sys
from pathlib import Path
from rebuild import binpath,packages

def crosscheck(tmp):
    names=["FixedCore.Third.Family."+n for n in ("exclude_profiles","sharp","cutoff")]
    names+=["Audit."+n for n in ("exclude","pointwise","extend","limit","uniform","witness")]
    env={**os.environ,"PATH":str(binpath)+os.pathsep+os.environ["PATH"],
         "LEAN_PATH":os.pathsep.join(map(str,[tmp,*packages])),"LEAN_NUM_THREADS":"3"}
    def run(command,output=subprocess.PIPE):
        result=subprocess.run(command,env=env,cwd=tmp,stdout=output,check=True)
        if output==subprocess.PIPE:
            return result.stdout.decode().strip()
    export=tmp/"audit.jsonl"
    with export.open("wb") as f:
        run([binpath/"leanexport","Specification","--",*names],f)
    with export.open("rb") as f:
        meta=json.loads(f.readline())["meta"]
        assert meta["lean"]["version"]=="4.36.0"
    print("Proof export",meta["format"]["version"],flush=True)
    pp=tmp/"types.txt"
    pp.write_text("")
    allowed=["propext","Quot.sound","Classical.choice"]
    opts={"export_file_path":export.name,"permitted_axioms":allowed,
        "unpermitted_axiom_hard_error":True,"nat_extension":True,"string_extension":True,
        "pp_declars":names,"pp_output_path":pp.name,"print_success_message":True,
        "pp_options":{"proofs":False,"width":110},"num_threads":3}
    config=tmp/"nanoda.json"
    config.write_text(json.dumps(opts))
    result=run([binpath/"nanoda_bin",config.name])
    assert "with no errors" in result,result
    print(result,flush=True)
    decls=pp.read_text()
    for n in names:
        assert ("theorem "+n+" ") in decls or ("theorem "+n+"\n") in decls,n
    ax=re.findall(r'^axiom ([^ {\n]+)',decls,re.M)
    assert sorted(a.removesuffix(".{u}").rstrip(".") for a in ax)==sorted(allowed),ax
    print("Nanoda verified",len(names),"requested declarations and exactly",", ".join(allowed),flush=True)
    result=run([binpath/"leanchecker","--from-export",export.name])
    assert "Lean default kernel accepts the solution" in result,result
    print(result,flush=True)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    crosscheck(Path(sys.argv[1]).resolve())

