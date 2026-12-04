```python
import sys, tempfile, pathlib, importlib.util
from pysat.solvers import Solver

work = pathlib.Path(tempfile.mkdtemp(prefix="irr10-", dir=".")).resolve()
src = r'''
from itertools import product, combinations
from functools import lru_cache

M = 12
I = tuple(range(M))

def swap(p,k):
    return p[:k] + (p[k+1],p[k]) + p[k+2:]

@lru_cache(None)
def closed_words(n):
    out = []
    for r in range(1,n//2+1):
        for gaps in product((1,2),repeat=r-1):
            cuts = [0]
            for g in gaps:
                cuts.append(cuts[-1]+g)
            for w in product(cuts,repeat=n):
                if any(w.count(c)<2 for c in cuts):
                    continue
                path = [I]
                for k in w:
                    path.append(swap(path[-1],k))
                if path[-1]==I:
                    out.append((w,tuple(path)))
    return out

def schedules(n):
    reps = set()
    for idx in combinations(range(10),n):
        s = tuple(int(t not in idx) for t in range(10))
        reps.add(min(s[t:]+s[:t] for t in range(10)))
    return sorted(reps)

def increments(s):
    a=b=0
    p=[(a,b)]
    for i in s:
        if i: b+=1
        else: a+=1
        p.append((a,b))
    return p

def admissible_words(s,i):
    # The canonical rotation starts with 0 and ends with 1.
    runs=[]
    t=q=0
    while t<len(s):
        u=t+1
        while u<len(s) and s[u]==s[t]: u+=1
        if s[t]==i:
            runs.append((q,q+u-t))
            q+=u-t
        t=u
    for w,path in closed_words(q):
        ok=True
        for a,b in runs:
            for j in range(a,b):
                for h in range(j+2,b+1):
                    p,z=path[j],path[h]
                    d=[k for k in range(M) if p[k]!=z[k]]
                    if not d or (len(d)==2 and d[1]==d[0]+1):
                        ok=False
                        break
                if not ok: break
            if not ok: break
        if ok: yield w,path

def shapes(s):
    ix=increments(s)[:-1]
    aa=list(admissible_words(s,0))
    bb=list(admissible_words(s,1))
    for w,p in aa:
        for v,q in bb:
            if len({(p[a],q[b]) for a,b in ix})==10:
                yield w,v
'''
(work/"shapes.py").write_text(src)
sys.path.insert(0,str(work))
import shapes
print("DIRECTORY",work)
print("Optional exact solvers:", {p:bool(importlib.util.find_spec(p)) for p in ("z3","ortools","ppl","pysmt")})
for name in ("cadical195","glucose42","minisat22"):
    try:
        with Solver(name=name,bootstrap_with=[[1],[-1]]) as s:
            print(name,s.solve())
    except Exception as e:
        print(name,type(e).__name__)
for n in (2,4,6,8):
    print("closed words",n,len(shapes.closed_words(n)))
for n in (2,4):
    total=0
    for s in shapes.schedules(n):
        count=sum(1 for _ in shapes.shapes(s))
        total+=count
        if count:
            print("schedule",''.join(map(str,s)),count)
    print("split",n,10-n,"simple chord-tested shapes",total)
```
