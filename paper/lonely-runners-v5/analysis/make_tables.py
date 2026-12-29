"""Reconcile exact transcripts and write the paper's numerical tables."""
from pathlib import Path
from fractions import Fraction as Q
import json, re, sys

if not __debug__:
    sys.exit("Run Python without -O")
sys.set_int_max_str_digits(0)
root = Path(__file__).resolve().parents[1]
def read(name):
    return (root/"data"/"raw"/(name+".txt")).read_text()
def rat(file, label):
    return Q(re.search(r"^" + label + r" (\d+/\d+)$", read(file), re.M)[1])
def fmt(n):
    return f"{n:,}".replace(",", "{,}")
def finite(fn):
    data = {}
    for n, a, b, h, denom in re.findall(
            r"n (\d+) helpers \d+ saved (\d+) ordinary (\d+) total (\d+) radius 1/(\d+)", read(fn)):
        n, h = int(n), int(h)
        assert n + h + 1 == int(denom) and int(a) + int(b) == h
        data[n] = h
    return data

prev, now = map(finite, ["finite68", "finite78"])
assert len(now) == 10 and all(now[n] >= h for n, h in prev.items())
for n, h, denom in re.findall(r"n (\d+) h (\d+) gamma 1/(\d+)", read("deep")):
    assert now[int(n)] == int(h) == int(denom)-int(n)-1
alpha = rat("million", "alpha")
assert 0 < alpha == rat("deep", "alpha") < 1
rec = 1/alpha - 1
ceil = rat("room", "ceiling")
assert (Q("87.93571") < rec < Q("87.93572")) and Q("87.92876") < 1/ceil - 1 < rec
rules, checks, added = map(int, re.search(r"rules (\d+) interval checks (\d+) additional (\d+)", read("finite78")).groups())
assert len(read("rules").strip().splitlines()) == rules - 68 == 10
assert checks-added == 14954
totals = list(map(int, read("stats").strip().splitlines()[-1].split()[1:]))
assert totals == [sum(int(s.split()[i]) for s in read("stats").splitlines() if s and s[0].isdigit()) for i in range(1,5)]
assert totals[-1] == 0
floors = {}
for f in ("uniform", "improved"):
    for d, H, N in re.findall(r"^d (\S+)\nterms [^\n]+ H (\d+)\n.*?^full checks [^\n]*n threshold (\d+)", read(f), re.S|re.M):
        floors[str(float(Q(d))).removesuffix(".0")] = [int(H), int(N)]
assert len(floors) == 4 and floors["88"][1] in now
metrics = dict(previous=prev, savings=now, rules=rules, checks=checks, added=added,
               height=totals, floor_limits=floors, reciprocal=str(rec), model_lower_reciprocal=str(1/ceil-1))
(root / "metrics.json").write_text(json.dumps(metrics,indent=2)+"\n")
def tab(name, cols, labels, rows):
    body = "\n".join(" & ".join("$"+w+"$" for w in row)+r" \\" for row in rows)
    (root/"tables"/(name+".tex")).write_text(
        r"\begin{tabular}{@{}"+cols+r"@{}}\toprule"+"\n"+labels+r" \\\midrule"+"\n"+body+"\n"+r"\bottomrule\end{tabular}"+"\n")
tab("finite","rrrrr",r"$n$ & Earlier $h$ & New $h$ & Gain & $n+h+1$",
    [[fmt(x) for x in (n,prev[n],h,h-prev[n],n+h+1)] for n,h in now.items() if n in prev])
tab("floors","rrr",r"$d$ & $H$ & First $n$ covered",
    [[d,fmt(H),fmt(N)] for d,(H,N) in floors.items()])
macros = dict(ShiftDenom=f"{(-(-rec*100000//1))/100000:.5f}",
              MenuLimit=f"{((1/ceil-1)*100000//1)/100000:.5f}",PhaseChecks=fmt(checks),
              NewChecks=fmt(added), SeedStart=fmt(floors["88"][1]),
              Profiles=fmt(totals[0]), States=fmt(totals[1]), Leaves=fmt(totals[2]))
(root/"numbers.tex").write_text("".join("\\newcommand{\\"+k+"}{"+v+"}\n" for k,v in macros.items()))
print(f"{checks} interval checks, {len(now)} witnesses, {len(floors)} tails, {totals[-1]} remaining census profiles")
