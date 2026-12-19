```python
import itertools as it, time
from functools import lru_cache
from pysat.solvers import Solver

def run(k, limit):
    t0=time.monotonic()
    E=[tuple(sorted((i,(i+1)%5))) for i in range(5)]+[(i,h) for h in (5,6) for i in range(5)]
    ix={e:i for i,e in enumerate(E)}
    cycles=[]
    for l in (3,4,5):
        for v in it.combinations(range(7),l):
            es=[j for j,(a,b) in enumerate(E) if a in v and b in v]
            if len(es)==l and all(sum(a in E[j] for j in es)==2 for a in v):
                cycles.append(es)
    assert sorted(map(len,cycles))==[3]*10+[4]*5+[5]
    cuts=[tuple(((s>>a)^(s>>b))&1 for a,b in E) for s in range(64)]
    ids=it.count(1); C=[]
    X=[tuple(next(ids) for _ in range(k)) for e in E]
    for x in X: C.extend([-b,a] for a,b in zip(x,x[1:]))
    B=[[-x[0] if d else x[-1] for x,d in zip(X,c)] for c in cuts]

    # Reify just the requested threshold, not every unary digit of the final sum.
    @lru_cache(None)
    def digit(ts,h):
        if len(ts)==1:
            t=ts[0]
            return X[t-1][h-1] if t>0 else -X[-t-1][k-h]
        if ts[0]<0:
            return -digit(tuple(-t for t in ts),len(ts)*k+1-h)
        i=len(ts)//2
        a,b=ts[:i],ts[i:]
        A,B=len(a)*k,len(b)*k
        z=next(ids)
        for j in range(max(0,h-B),min(A,h)+1):
            C.append(([-digit(a,j)] if j else [])+
                     ([-digit(b,h-j)] if h-j else [])+[z])
        for j in range(max(0,h-1-B),min(A,h-1)+1):
            q=h-1-j
            C.append(([digit(a,j+1)] if j<A else [])+
                     ([digit(b,q+1)] if q<B else [])+[-z])
        return z

    for es in cycles:
        l=len(es)
        local=[sum(c[e]<<i for i,e in enumerate(es)) for c in cuts]
        for f in range(1<<l):
            w=f.bit_count()
            if w%2!=1: continue
            ts=tuple(-(e+1) if f>>i&1 else e+1 for i,e in enumerate(es))
            H=k-l+(w+3)//2
            C.append([digit(ts,H)])
            for cf,cl in zip(local,B):
                loss=(cf^f).bit_count()-1
                if loss: cl.append(-digit(ts,H+loss))
    C.extend(B)
    for d,r,h in it.product((1,-1),range(5),range(2)):
        pi=[(d*i+r)%5 for i in range(5)]+[5+h,6-h]
        guard=[]
        for i,(a,b) in enumerate(E):
            j=ix[tuple(sorted((pi[a],pi[b])))]
            if i==j: continue
            x,y=X[i],X[j]
            C.extend(guard+[-u,v] for u,v in zip(x,y))
            z=next(ids)
            for s in range(k+1):
                C.append(guard+([-x[s-1]] if s else [])+
                         ([y[s]] if s<k else [])+[z])
            guard=[-z]
    with Solver(name='cadical195',bootstrap_with=C) as S:
        ok=None
        while ok is None and time.monotonic()-t0<limit:
            S.conf_budget(6000)
            ok=S.solve_limited()
        print(k, "EXHAUSTED (zero)" if ok is False else "IRREDUCIBLE" if ok else "unresolved",
              "clauses",len(C),"conflicts",S.accum_stats()["conflicts"],
              "seconds",round(time.monotonic()-t0,2),flush=True)
        if ok:
            model=S.get_model()
            print("edges",E,"p",tuple(1+sum(model[z-1]>0 for z in x) for x in X),flush=True)

deadline=time.monotonic()+282
for k,cap in [(9,100),(10,130),(11,140),(12,160),(13,180),(14,200)]:
    left=deadline-time.monotonic()
    if left<5: break
    run(k,min(left,cap))
```
