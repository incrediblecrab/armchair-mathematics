```python
from pathlib import Path
import json

work = Path("/tmp/lr8_alltwo_g5iegl5o")
assert (work / "cases.json").is_file()
engine = r'''
from functools import cache, lru_cache

def conjugate(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

def boundary(mu, gaps, transposed):
    lam = tuple(sum(gaps[i:]) for i in range(8))
    nu = tuple(x+2 for x in lam)
    if transposed:
        lam, mu, nu = map(conjugate, (lam, mu, nu))
        lam += (0,)*(len(nu)-len(lam))
    return lam, tuple(x for x in mu if x), nu

@lru_cache(maxsize=12000)
def row_options(target, p, width, left):
    # Adding a row must preserve the ballot condition in reverse reading order:
    # q[j] <= p[j-1]. The remaining `left` strips also imply q[j] >= target[j+left].
    k = len(p)
    hi = tuple(min(target[j], p[j-1] if j else target[0])-p[j] for j in range(k))
    lo = tuple(max(0, target[j+left]-p[j]) if j+left < k else 0 for j in range(k))
    if any(a>b for a,b in zip(lo,hi)):
        return ()
    slo, shi = [0]*(k+1), [0]*(k+1)
    for j in reversed(range(k)):
        slo[j] = slo[j+1]+lo[j]
        shi[j] = shi[j+1]+hi[j]
    out, x = [], [0]*k
    def add(j, w):
        if j == k:
            out.append((tuple(a+b for a,b in zip(p,x)),
                        tuple(i+1 for i,t in enumerate(x) for _ in range(t))))
            return
        for t in range(max(lo[j],w-shi[j+1]), min(hi[j],w-slo[j+1])+1):
            x[j] = t
            add(j+1,w-t)
    if slo[0] <= width <= shi[0]:
        add(0,width)
    return tuple(out)

def tableaux(lam, mu, nu, m, witnesses=False):
    target = tuple(m*x for x in mu)
    width = tuple(m*(b-a) for a,b in zip(lam,nu))
    n = len(width)
    gap = (width[0],) + tuple(m*(a-b) for a,b in zip(lam,lam[1:]))
    start = (0,)*len(mu)
    def moves(i,p,top):
        g = gap[i]
        for q,row in row_options(target,p,width[i],n-1-i):
            if all(a<b for a,b in zip(top,row[g:])):
                yield q,row
    @cache
    def count(i,p,top):
        if i == n:
            return int(p == target)
        return sum(count(i+1,q,row) for q,row in moves(i,p,top))
    total = count(0,start,())
    tabs = []
    if witnesses:
        def collect(i,p,top,path):
            if i == n:
                tabs.append(path)
                return
            for q,row in moves(i,p,top):
                if count(i+1,q,row):
                    collect(i+1,q,row,path+(row,))
        collect(0,start,(),())
        assert len(tabs) == total
    count.cache_clear()
    return total,tabs
'''
(work / "engine.py").write_text(engine, encoding="ascii")
exec(engine)

from collections import Counter
import time
cases = json.loads((work / "cases.json").read_text())
out = work / "stretches.jsonl"
done = {}
if out.exists():
    for line in out.read_text().splitlines():
        i, f, tabs = json.loads(line)
        done[i] = f
t0 = time.monotonic()
with out.open("a", encoding="ascii") as fp:
    for i, (mu, gaps) in enumerate(cases):
        if i in done:
            continue
        f, tabs = [], []
        for transposed in (False, True):
            triple = boundary(mu, gaps, transposed)
            base, words = tableaux(*triple, 1, witnesses=True)
            assert base == 3, (i, triple, base)
            second, _ = tableaux(*triple, 2)
            f.append(second)
            tabs.append(words)
        fp.write(json.dumps([i,f,tabs], separators=(",",":"))+"\n")
        fp.flush()
        done[i] = f
        if any(x not in (5,6) for x in f):
            print("EXCEPTION:", i, mu, gaps, f, flush=True)
            break
        if time.monotonic()-t0 > 245:
            break

print("completed both orientations:", len(done), "/", len(cases))
print("(ordinary F(2), transposed F(2)):", sorted(Counter(map(tuple,done.values())).items()))
for pair in sorted(set(map(tuple,done.values()))):
    i = next(i for i,f in done.items() if tuple(f)==pair)
    print("first representative:", pair, "case", i, "(mu,gaps)", cases[i])
```
