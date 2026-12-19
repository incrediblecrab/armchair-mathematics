```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from pysat.solvers import Solver
from time import monotonic

pc = int.bit_count
W, Z = 15, 496
Klist = [k for k in range(512) if pc(k) == 3]
v = {1:F(5,6), 2:F(3,5), 3:F(1,6)}
def subs(s):
    u = s
    while True:
        yield u
        if not u: break
        u = (u-1)&s

def missed(mode,A,B,Y):
    allowed = [m for m in range(512)
               if all(m==p or m&p not in (p,m) for p in (A,B))
               and (mode=="b" or m&Y!=Y)]
    clauses = [[-1-m,-1-n] for i,m in enumerate(allowed) for n in allowed[i+1:]
               if m&n in (m,n)]
    clauses += [[1+A],[1+B]]
    groups = Counter()
    cells = Counter((bool(x&W),bool(x&A),bool(x&B),bool(x&Y)) for x in (1<<i for i in range(9)))
    cellm = [sum(x for x in (1<<i for i in range(9))
                 if (bool(x&W),bool(x&A),bool(x&B),bool(x&Y))==c) for c in sorted(cells)]
    reps = {}
    for K in Klist:
        s=pc(W&~K)
        if s not in v: continue
        key=tuple(pc(K&c) for c in cellm)
        groups[key]+=1;reps[key]=K
    total=Counter()
    for key,K in reps.items():
        I,O=W&~K,W&K
        extra=[]
        for r in subs(O):
            opts=[]
            for u in subs(K):
                if u&O!=r: continue
                q=513+u
                opts.append(q)
                for tr in subs(I):
                    extra.append([-q]+[1+m for m in allowed if m&(I|K)==tr|u])
            extra.append(opts)
        with Solver(name='g4',bootstrap_with=clauses+extra) as sol:
            ok=sol.solve()
        if not ok: total[pc(I)]+=groups[key]
    # The unmarked baseline has rank-four split coefficients v. Whenever W is
    # marked but its outside part cannot be shattered by P_I, all v is slack.
    return tuple(total[s] for s in (1,2,3)),3*sum(v[s]*total[s] for s in (1,2,3))

start=monotonic()
for mode in ("b","t"):
    cases={}
    holes=[0] if mode=="b" else [Z^256]
    for Y in holes:
        for E in subs(Z):
            A=W|E
            for B in subs(Z):
                if B&E==B or B==Z or (mode=="b" and E==0):continue
                if mode=="t" and (E&Y==Y or B&Y==Y):continue
                key=(pc(E),pc(B),pc(E&B)) if mode=="b" else (
                    pc(E&Y),pc(B&Y),pc(E&B&Y),int(bool(E&256)),int(bool(B&256)))
                cases.setdefault(key,(A,B,Y))
    scores=[]
    for key,(A,B,Y) in cases.items():
        counts,score=missed(mode,A,B,Y)
        scores.append((score,key,counts))
    scores.sort()
    print(mode,"witness geometries",len(scores),"seconds",round(monotonic()-start,1),
          "guaranteed baseline coefficients and frequencies",
          sorted((str(k),n) for k,n in Counter(x[0] for x in scores).items()),flush=True)
    print("weakest geometries (coefficient,geometry,missed split counts at inside ranks 1,2,3):",
          [(str(a),b,c) for a,b,c in scores[:12]],flush=True)
```
