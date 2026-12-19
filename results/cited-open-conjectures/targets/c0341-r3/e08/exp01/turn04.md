```python
import itertools, time, shutil, importlib.util
from functools import lru_cache
from pysat.solvers import Solver, SolverNames

print("available", {x: shutil.which(x) for x in ("normaliz","z3","cvc5","g++")},
      {x: importlib.util.find_spec(x) is not None for x in ("PyNormaliz","z3","ortools","highspy")},
      flush=True)

def build(k):
    E=sorted({tuple(sorted((i,(i+1)%5))) for i in range(5)} |
             {(i,h) for i in range(5) for h in (5,6)})
    m=len(E); ix={e:i for i,e in enumerate(E)}
    cycles=[]
    for l in range(3,8):
        for vs in itertools.combinations(range(7),l):
            es=[j for j,(a,b) in enumerate(E) if a in vs and b in vs]
            if len(es)==l and all(sum(v in E[j] for j in es)==2 for v in vs):
                cycles.append(es)
    assert sorted(map(len,cycles))==[3]*10+[4]*5+[5]
    cuts=[tuple(((s>>a)^(s>>b))&1 for a,b in E) for s in range(64)]
    ids=itertools.count(1); C=[]
    X=[tuple(next(ids) for i in range(k)) for e in E]
    for x in X: C.extend([[-b,a] for a,b in zip(x,x[1:])])
    blockers=[[-x[0] if d else x[-1] for x,d in zip(X,c)] for c in cuts]
    @lru_cache(None)
    def cnt(ts):
        if len(ts)==1:
            t=ts[0]; a=X[abs(t)-1]
            return a if t>0 else tuple(-b for b in a[::-1])
        mid=len(ts)//2
        a,b=cnt(ts[:mid]),cnt(ts[mid:])
        z=tuple(next(ids) for _ in range(len(a)+len(b)))
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j: C.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[i+j-1]])
                if i+j<len(z): C.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[i+j]])
        C.extend([[-v,u] for u,v in zip(z,z[1:])])
        return z
    for es in cycles:
        l=len(es)
        local=[sum(c[e]<<i for i,e in enumerate(es)) for c in cuts]
        for f in range(1<<l):
            w=f.bit_count()
            if w%2!=1: continue
            z=cnt(tuple(-(e+1) if f>>i&1 else e+1 for i,e in enumerate(es)))
            H=k-l+(w+3)//2
            if H>0: C.append([z[H-1]])
            for cf,B in zip(local,blockers):
                loss=(cf^f).bit_count()-1
                if loss and H+loss>0: B.append(-z[H+loss-1])
    C.extend(blockers)
    # First compare all rim labels, then the spokes.
    order=[i for i,(a,b) in enumerate(E) if b<5]+[i for i,(a,b) in enumerate(E) if b>=5]
    for d,r,h in itertools.product((1,-1),range(5),range(2)):
        pi=[(d*i+r)%5 for i in range(5)]+[5+h,6-h]
        perm=[ix[tuple(sorted((pi[a],pi[b])))] for a,b in E]
        guard=[]
        for i in order:
            j=perm[i]
            if i==j: continue
            x,y=X[i],X[j]
            for a,b in zip(x,y): C.append(guard+[-a,b])
            nxt=next(ids)
            for s in range(k+1):
                C.append(guard+([-x[s-1]] if s else [])+([y[s]] if s<k else [])+[nxt])
            guard=[-nxt]
    return C,X

def test(k,solver,seconds):
    C,X=build(k)
    start=time.monotonic()
    try:
        S=Solver(name=solver,bootstrap_with=C)
    except Exception as exc:
        print(solver,type(exc).__name__,flush=True)
        return
    with S:
        ok=None
        while ok is None and time.monotonic()-start<seconds:
            S.conf_budget(3000)
            ok=S.solve_limited()
        print("k",k,solver,("UNSAT" if ok is False else "SAT" if ok else "timeout"),
              S.accum_stats(),round(time.monotonic()-start,2),flush=True)
        if ok:
            a=S.get_model()
            print("irreducible",tuple(1+sum(a[v-1]>0 for v in x) for x in X),flush=True)

for k,solver,seconds in [(7,"cadical195",85),(8,"cadical195",80),
                         (14,"cadical195",55),(7,"maplechrono",45)]:
    test(k,solver,seconds)
```
