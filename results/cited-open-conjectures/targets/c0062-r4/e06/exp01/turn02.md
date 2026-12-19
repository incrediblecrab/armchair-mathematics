```python
from pathlib import Path
import gzip, json, time

out = Path("/home/runner/work/_temp/w/macdonald-prefix-ud4psxhh")
src = r'''
from itertools import accumulate
from collections import Counter

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def prepare(lam, mu, terms, full):
    n = sum(lam)
    lo = min(a for a,b,c in terms)
    bot = min(b for a,b,c in terms)
    rows = {}
    for a,b,c in terms:
        p = rows.setdefault(a-lo, [])
        b -= bot
        if b >= len(p):
            p.extend([0]*(b+1-len(p)))
        p[b] = c
    h = n-len(mu)
    if full:
        for m in Counter(mu).values():
            for j in range(2,m+1):
                for a,p in rows.items():
                    r = list(accumulate(p+[0]*(j-1)))
                    rows[a] = [v-(r[i-j] if i>=j else 0) for i,v in enumerate(r)]
    while h and all(sum(p)==0 for p in rows.values()):
        rows = {a:trim(list(accumulate(p))) for a,p in rows.items()}
        h -= 1
    if not h:
        h = 1
        rows = {a:[x-y for x,y in zip(p+[0],[0]+p)] for a,p in rows.items()}
    J = [(a,b,c) for a,p in rows.items() for b,c in enumerate(p) if c]
    return J,h,lo,bot

def newton1(r):
    while r:
        if r[0]<0:
            return False
        r = [y-x for x,y in zip(r,r[1:])]
    return True

def newton2(grid):
    while grid:
        if not newton1(grid[0]):
            return False
        grid = [[y-x for x,y in zip(u,v)] for u,v in zip(grid,grid[1:])]
    return True

def check(lam,mu,terms,full=False,extra=0):
    J,h,lo,bot = prepare(lam,mu,terms,full)
    A = max(a for a,b,c in J)
    B = max(b for a,b,c in J)
    K = B+1+extra*h
    T = []
    stats = Counter()
    for k in range(1,K+h):
        r = [0]*(1+max(A*k+B,(A+1)*k-1))
        for a,b,c in J:
            r[a*k+b] += c
        for _ in range(h):
            r = list(accumulate(r))
            assert r[-1]==0,(lam,mu,k,h,"inexact division")
        if min(r)<0:
            d = next(d for d,v in enumerate(r) if v<0)
            return ("negative", k, lo*k+bot+d,r[d]),stats
        if k<K:
            stats["small_k_degree_entries"] += A*k+B+1
        else:
            T.append(r)
    for a in range(A+1):
        for b in range(K-1):
            line = [r[a*(K+i)+b] for i,r in enumerate(T)]
            if not newton1(line):
                return ("mixed line",a,b,K),stats
            stats["lines"] += 1
        grid = [[T[x+y][a*(K+x+y)+K-1+x] for y in range(h-x)] for x in range(h)]
        if not newton2(grid):
            return ("mixed gap",a,K),stats
        stats["gaps"] += 1
    return None,stats

def run_degree(data):
    totals = Counter()
    unresolved = []
    for lam,mu,terms in data:
        for full,extra in [(False,0),(True,0),(True,2)]:
            failure,stats = check(lam,mu,terms,full,extra)
            if not failure:
                totals.update(stats)
                totals["full_factor_used" if full else "stripped_factor_sufficient"] += 1
                totals["extra_threshold"] += bool(extra)
                break
            if full and failure[0]=="negative":
                break
        if failure:
            unresolved.append((lam,mu,failure))
    return dict(totals),unresolved
'''
(out/"cert.py").write_text(src)
exec(src)
start=time.monotonic()
for n in range(2,12):
    with gzip.open(out/f"core-{n}.json.gz","rt") as f:
        data=json.load(f)
    totals,unresolved=run_degree(data)
    print(n,totals,"unresolved",len(unresolved),unresolved[:2],
          "seconds",round(time.monotonic()-start,2),flush=True)
    (out/f"status-{n}.json").write_text(json.dumps([totals,unresolved]))
```
