```python
from pathlib import Path
from itertools import combinations
from functools import cache
from collections import Counter
import json

work = Path("ray31-1fkx54z2")
if not work.is_dir():
    work = Path("/home/runner/work/_temp/w/ray31-1fkx54z2")

@cache
def axes(p):
    def canonical(T):
        return min(tuple(sorted((z-x)*pow((y-x)%p,-1,p)%p for z in T))
                   for x in T for y in T if x!=y)
    return tuple(sorted({canonical((0,1,z)) for z in range(2,p)}))

@cache
def marked(p,b):
    # A shear z -> z+h*t translates the marked fiber without changing A.
    return tuple(B for tail in combinations(range(1,p),b-1)
                 for B in [(0,)+tail]
                 if B==min(tuple(sorted((v-u)%p for v in B)) for u in B))

@cache
def tight_tables(p,A,b):
    k = len(A)+b-1
    rows = []
    for B in marked(p,b):
        C = tuple(sorted({(v-u)%p for u in A for v in B}))
        if len(C)>k:
            continue
        assert len(C)==k
        axis = {}
        both = {}
        for t in range(2,p):
            J = set.intersection(*[{(a+t*c)%p for c in C} for a in A])
            I = J.intersection(*[{(v+(t-1)*c)%p for c in C} for v in B])
            if J:
                axis[t] = tuple(sorted(J))
            if I:
                both[t] = tuple(sorted(I))
        rows.append((B,C,axis,both))
    return tuple(rows)

def fits(r, table):
    sizes = sorted(map(len,table.values()),reverse=True)
    return len(sizes)>=len(r) and all(v<=w for v,w in zip(r,sizes))

@cache
def tight_ok(p,A,r,stage):
    return any(fits(r[1:],row[stage]) for row in tight_tables(p,A,r[0]))

for p in (29,31):
    saved = json.loads((work/f"p{p}.json").read_text())
    rejected, survivors = [], []
    counts = Counter()
    witnesses = Counter()
    for rec in saved:
        rr = tuple(map(tuple,rec["r"]))
        assert rec["m"]==3 and sum(map(sum,rr))==p-3
        for caps in rec["c"]:
            if any(rr[i]==rr[i-1] and caps[i]<caps[i-1] for i in range(1,len(rr))):
                continue
            assert 1+sum(caps)+sum(rec["out"])<=p
            tight = sorted((i for i,(r,k) in enumerate(zip(rr,caps))
                            if r[0]>=2 and k==3+r[0]-1),
                           key=lambda i:(rr[i][0],-len(rr[i]),i))
            entry = dict(r=rr,c=caps,out=rec["out"])
            live = list(axes(p))
            dead = {}
            for stage in (2,3):
                now = []
                for A in live:
                    bad = next((i for i in tight if not tight_ok(p,A,rr[i],stage)),None)
                    if bad is None:
                        now.append(A)
                    else:
                        dead[str(A)] = (stage,bad)
                live = now
                if not live:
                    counts[("axis" if stage==2 else "marked")] += 1
                    # Prefer one ray certifying rejection for *all* axis shapes.
                    j = next((i for i in tight
                              if all(not tight_ok(p,A,rr[i],stage) for A in axes(p))),None)
                    witnesses[(stage,rr[j] if j is not None else "mixed")] += 1
                    entry.update(stage=stage,witness=j,dead=dead)
                    rejected.append(entry)
                    break
            else:
                counts["remaining"] += 1
                entry.update(axes=live,dead=dead)
                survivors.append(entry)
    dest = work/f"tight-{p}.json"
    with dest.open("x") as f:
        json.dump(dict(rejected=rejected,survivors=survivors),f,separators=(",",":"))
    print(p,"axes",axes(p),"assignments",len(rejected)+len(survivors),
          "rejection stages",dict(counts),"witnesses",dict(witnesses))
    for A in axes(p):
        for b in (2,3):
            for B,C,J,I in tight_tables(p,A,b):
                print("tight certificate",p,A,B,C,"axis capacities",
                      {t:len(v) for t,v in J.items()},"marked intersections",I)
    print("remaining ray signatures with multiplicity",
          Counter((tuple(r),k) for row in survivors for r,k in zip(row["r"],row["c"])))
    print("remaining common axes",Counter(tuple(map(tuple,s["axes"])) for s in survivors),
          flush=True)
```
