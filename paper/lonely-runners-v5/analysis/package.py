"""Collect the self-contained manuscript and verification material after run_all.sh."""
import hashlib
from pathlib import Path
import re
import zipfile

root = Path(__file__).resolve().parents[1]
out = root/"lonely-runners-v5-source.zip"
docs = ["main.tex","main.bbl","main.pdf","numbers.tex","metrics.json","references.bib",
        "README.md","run_all.sh","RELEASE_NOTES_v5.0.0.md","LICENSE",
        "analysis/make_tables.py","analysis/package.py","analysis/reference_audit.md"]
files = {root/name for name in docs}
files.update((root/"parts").glob("*.tex"))
files.update((root/"parts").glob("*.bib"))
for d in ("data","repro","tables","figures"):
    for f in (root/d).rglob("*"):
        if not f.is_file() or any(t.startswith(".") or t=="__pycache__" for t in f.relative_to(root).parts):
            continue
        assert not f.is_symlink()
        assert f.suffix in {".txt",".log",".json",".tex",".sh",".py",".cpp",".lean",".md"},f
        files.add(f)
assert (root/"repro/shifted/new/rules.txt").read_bytes()==(root/"data/raw/rules.txt").read_bytes()
assert (root/"repro/2026-12-26_unit/height/stats.txt").read_bytes()==(root/"data/raw/stats.txt").read_bytes()
for f in files:
    assert f.is_file(), f
    if f.suffix not in (".pdf",):
        data=f.read_text()
        assert not re.search(r'/(Users|home)/[a-zA-Z0-9_-]+/',data),f
    if f.suffix==".md":
        for url in re.findall(r'\]\(([^)\s]+)\)',data):
            if '://' in url or url.startswith('#'):
                continue
            x=(f.parent/url.split('#')[0]).resolve()
            assert x in files or (x.is_dir() and any(x in p.parents for p in files)),(f,url)
sources={f.relative_to(root).as_posix():f.read_bytes() for f in sorted(files)}
def digest(b):
    return hashlib.sha256(b).hexdigest()
sources["SHA256SUMS.txt"]="".join(digest(b)+"  "+name+"\n" for name,b in sources.items()).encode()
with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_DEFLATED) as z:
    for name,data in sources.items():
        info=zipfile.ZipInfo("lonely-runners-v5/"+name, (2026,12,29,12,0,0))
        info.create_system=3
        info.external_attr=(0o100755 if name.endswith(".sh") else 0o100644)<<16
        z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED)
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None
(root/"SHA256SUMS.txt").write_text("".join(digest(f.read_bytes())+"  "+f.name+"\n" for f in [root/"main.pdf",out]))
print("Packaged",len(files),"files and internal checksums")
