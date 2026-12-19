```python
from itertools import combinations, product
from collections import Counter, defaultdict

def run(n):
    T = [(a,b,s) for a,b in combinations(range(n),2) for s in (1,-1)]
    def refl(v,t):
        a,b,s = t
        z = list(v)
        z[a],z[b] = s*v[b],s*v[a]
        return tuple(z)
    def split(v):
        return (tuple((x//2 if abs(x)==2 else 0) for x in v),
                tuple((x>0)-(x<0) for x in v))
    def sig(v):
        return (tuple(sorted(v[:2])),tuple(sorted(v[2:4])),
                tuple(sorted(abs(x) for x in v[4:] if x)))
    def escmap(k):
        dom = (1,)*k+(0,)*(n-k)
        out = {}
        for t in T:
            z = refl(dom,t)
            if z!=dom:
                assert z not in out
                out[z] = t
        return dom,out
    f0,ef = escmap(2)
    g0,eg = escmap(4)
    def defect(v):
        f,g = split(v)
        if f==f0 or g==g0: return -1
        return 2-len({e for e in (ef.get(f),eg.get(g)) if e is not None})
    # Generate every zero flag: each fundamental weight must be one
    # reflection from dominant, and the two escapes must be distinct.
    zeros = []
    for f,tf in ef.items():
        for g,tg in eg.items():
            if tf!=tg and all(not a or a==b for a,b in zip(f,g)):
                zeros.append(tuple(a+b for a,b in zip(f,g)))
    assert all(defect(v)==0 and len(sig(v)[2])<=1 for v in zeros)

    # Overapproximate witness reachability by allowing free passage among
    # flags with the same signature. Only source flags of defect zero matter.
    positive_exit = set()
    edges = defaultdict(set)
    for v in zeros:
        k = sig(v)
        for t in T:
            a,b,s = t
            if v[a]-s*v[b]>=0: continue
            z = refl(v,t)
            d = defect(z)
            if d>0: positive_exit.add(k)
            if d==0: edges[k].add(sig(z))
    reach = set(positive_exit)
    while True:
        new = {k for k,neigh in edges.items() if reach & neigh} - reach
        if not new: break
        reach |= new
    candidates = sorted(v for v in zeros if sig(v) in reach)
    print("D",n,"zero flags",len(zeros),"zero signatures",len(set(map(sig,zeros))),
          "direct positive signatures",sorted(positive_exit),"reachable signatures",sorted(reach),
          "candidate flags",len(candidates),flush=True)

    def lift(v):
        block = lambda k: sorted(((i+1)*(1 if x>0 else -1)
                                  for i,x in enumerate(v) if abs(x)==k),
                                 key=lambda h:h if h>0 else 2*n+1+h)
        p = block(2)+block(1)
        rest = [i+1 for i,x in enumerate(v) if x==0]
        if sum(h<0 for h in p)%2: rest[-1] *= -1
        return tuple(p+rest)
    def left(p,t):
        a,b,s = t; a+=1; b+=1
        return tuple((1 if h>0 else -1)*
                     (s*b if abs(h)==a else s*a if abs(h)==b else abs(h)) for h in p)
    for v in candidates:
        u = lift(v)
        assert not any(v[4:])
        survivors = []
        for t in T:
            a,b,s = t
            if v[a]-s*v[b]>=0: continue
            z = refl(v,t)
            if defect(z)>0 and left(u,t)==lift(z):
                survivors.append((a+1,b+1,s,defect(z)))
        assert any(b<=5 for a,b,s,d in survivors)
        print("first four images of u",u[:4],"positive eligible (a,b,sign,q)",survivors)
    return {(lift(v)[:4]) for v in candidates}

assert run(8)==run(10)
```
