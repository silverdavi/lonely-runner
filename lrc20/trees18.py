"""Check the 34 archived tree units and compare the independent q=37 replay."""
import io
import lzma
import csv
import re
import tarfile
from hashlib import sha256
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACK = HERE / "trees18.tar.gz"
Q = (31, 37, 53, 71, 73)


def sha(b):
    return sha256(b).hexdigest()


def tsv(rows):
    out = io.StringIO()
    writer = csv.DictWriter(
        out, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n"
    )
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def fields(b):
    return {
        p[0]: p[1] for line in b.decode().splitlines() if len(p := line.split()) == 2
    }


def check(raw):
    with tarfile.open(mode="r:gz", fileobj=io.BytesIO(raw)) as bundle:

        def read(name):
            return bundle.extractfile(name).read()

        pins = {b: a for a, b in map(str.split, read("pins").decode().splitlines())}
        hashes = fields(read("hashes"))
        plan = {}
        for line in read("plan").decode().splitlines():
            q, mode, s, n, _, _, levels = line.split()
            assert mode == "mtree" and (int(q), int(s)) not in plan
            plan[int(q), int(s)] = int(n), int(levels)
        rows = []
        for q in Q:
            sizes = sorted(s for p, s in plan if p == q)
            assert sizes == list(range(min(sizes), 19))
            seen = set()
            for s in sizes:
                n, levels = plan[q, s]
                done = 0
                totals = set()
                for i in range(n):
                    key = f"mt-{q}-s{s}-{i}of{n}"
                    b = read(key + ".tar")
                    assert sha(b) == hashes[key]
                    with tarfile.open(mode="r:", fileobj=io.BytesIO(b)) as t:
                        files = {
                            a.name: t.extractfile(a).read() for a in t if a.isfile()
                        }
                    meta = fields(files["meta"])
                    assert (
                        meta["unit"] == key
                        and meta["q"] == str(q)
                        and meta["size"] == str(s)
                    )
                    assert meta["mctree_h_sha256"] == pins["bin/mctree_h"]
                    assert meta["sbdd2c_sha256"] == pins["bin/" + meta["sbdd2c_bin"]]
                    for h, name in re.findall(
                        r"^file (\w+) (.+)$", files["meta"].decode(), re.MULTILINE
                    ):
                        assert sha(files[name]) == h
                    ok = fields(files["l1.txt.ok"])
                    assert files["l1.txt.ok"].startswith(b"sbdd2 complete") and (
                        ok["K"],
                        ok["q"],
                        ok["den"],
                        ok["quota"],
                        ok["sample"],
                        ok["offset"],
                    ) == tuple(map(str, [s, q, 19, 0, n, i]))
                    assert int(ok["tasks_run"]) == len(range(i, int(ok["tasks_total"]), n))
                    done += int(ok["tasks_run"])
                    totals.add(int(ok["tasks_total"]))
                    data = lzma.decompress(files["l1.txt.xz"])
                    assert len(data) == int(ok["bytes"])
                    cover = data.splitlines()
                    assert len(cover) == int(ok["rows"])
                    counts = [len(x.split()) for x in cover]
                    assert all(min(sizes) <= z <= s for z in counts)
                    if s == 18:
                        seen.update(counts)
                    roots = lzma.decompress(files["roots.txt.xz"]).splitlines()
                    assert roots == [x for x, z in zip(cover, counts) if z == s]
                    chain = ",".join(["2"] * levels)
                    assert meta["chain"] == chain
                    a = fields(files["L0.txt.ok"])
                    d = fields(files["T.txt.ok"])
                    for mode, report in [("rootfile", a), ("dfs", d)]:
                        assert all(
                            report[z] == v
                            for z, v in {
                                "mode": mode,
                                "status": "COMPLETE",
                                "K": "18",
                                "q": str(q),
                                "chain": chain,
                                "open": "0",
                                "sampled": "0",
                                "samp": "-",
                                "shard": "0/1",
                                "notight": "0",
                            }.items()
                        )
                    assert (
                        int(a["input_nodes"]) == len(roots)
                        and d["input_nodes"] == a["rows"]
                    )
                    assert len(files["L0.txt"].splitlines()) == int(a["rows"])
                    assert d["qt"] == "343" and re.search(
                        b"^RESULT CLOSED", files["T.log"], re.MULTILINE
                    )
                    mods = [
                        int(x)
                        for x in re.findall(
                            rb"^level \d+ N (\d+)", files["T.txt.ok"], re.MULTILINE
                        )
                    ]
                    assert mods == [q * 2**j for j in range(levels + 1)]
                    if q == 37:
                        log = (HERE / "replay37.txt").read_text()
                        levels_raw = re.findall(
                            rb"^level (\d+) N (\d+) nodes (\d+) dead \d+ tight (\d+)",
                            files["T.txt.ok"],
                            re.MULTILINE,
                        )
                        levels_new = re.findall(
                            rb"^L(\d+) N=(\d+) nodes=(\d+) tight=(\d+)",
                            log.encode(),
                            re.MULTILINE,
                        )
                        assert len(levels_raw) == 7 and levels_raw == levels_new
                        assert (
                            "K=18 q=37 J=6 qt=343 roots=1" in log
                            and "open=0" in log
                            and "RESULT CLOSED" in log
                        )
                    rows.append(
                        {
                            "q": q,
                            "unit": key,
                            "sha256": hashes[key],
                            "size": s,
                            "levels": levels,
                            "rows": len(cover),
                            "roots": len(roots),
                            "orbits": int(a["rows"]),
                            "reported_open": int(d["open"]),
                        }
                    )
                assert totals == {done}, (q, s, totals, done)
            assert seen <= set(sizes)
        assert len(rows) == len(hashes) == 34
        return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    rows = check(PACK.read_bytes())
    assert (HERE / "tree-units.tsv").read_text() == tsv(rows)
    print(
        Counter(r["q"] for r in rows),
        sum(r["roots"] for r in rows),
        "roots,",
        sum(r["orbits"] for r in rows),
        "reported orbits",
    )
