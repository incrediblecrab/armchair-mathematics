```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import reduce
from math import gcd, isqrt
import numpy as np
from pysat.solvers import Solver

# Construct catalogue candidates over Q in square and triangular affine
# coordinates. The test for simpliciality is made on the actual incidences,
# not inferred from the symmetry or an identification with a catalogue name.
def prim(v):
    d=reduce(gcd,v)
    if next(x for x in v if x)<0: d=-d
    return tuple(x//d for x in v)
def cross(u,v):
    a,b,c=u; d,e,f=v
    return prim((b*f-c*e,c*d-a*f,a*e-b*d))
def orbit(kind,u):
    seen={prim(u)}; todo=list(seen)
    while todo:
        a,b,c=todo.pop()
        rot=(-b,a,c) if kind==4 else (a-b,a,c)
        for v in (rot,(b,a,c)):
            v=prim(v)
            if v not in seen: seen.add(v); todo.append(v)
    return tuple(sorted(seen))
def flat_masks(A):
    D={}
    for i,j in combinations(range(len(A)),2):
        v=cross(A[i],A[j])
        D[v]=D.get(v,0)|(1<<i)|(1<<j)
    return tuple(D.values())
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def coloring(F,n,p):
    k=0; var={}
    for L in F:
        if L>>p&1:
            k+=1
            for i in bits(L^(1<<p)): var[i]=k
    assert len(var)==n-1
    with Solver(name='g3') as S:
        S.add_clause([1])
        for L in F:
            if L>>p&1 or L.bit_count()!=2: continue
            c=[var[i] for i in bits(L)]
            S.add_clause(c); S.add_clause([-x for x in c])
        if not S.solve(): return 'ordinary-UNSAT',None
        for L in F:
            if L>>p&1 or L.bit_count()==2: continue
            c=[var[i] for i in bits(L)]
            assert len(c)==len(set(c))
            S.add_clause(c); S.add_clause([-x for x in c])
            for q in combinations(c,4):
                for pair in combinations(q,2):
                    S.add_clause([-x if x in pair else x for x in q])
        if not S.solve(): return 'full-UNSAT',None
        M=set(S.get_model()); R=sum(1<<i for i,v in var.items() if v in M)
        B=((1<<n)-1)^R^(1<<p)
        for L in F:
            sizes=tuple((L&T).bit_count() for T in (1<<p,R,B))
            assert sizes.count(0)==1 and 1 in sizes
        return 'nice',(p,list(bits(R)),list(bits(B)))
def test(kind):
    sec=(1,1) if kind==4 else (1,-1)
    tmax=5 if kind==4 else 6
    seeds=[(0,0,1)]+[(a,b,c) for a,b in [(1,0),sec] for c in range(tmax+1)]
    base=[orbit(kind,u) for u in seeds]
    extra_seeds=([(2,1),(3,1),(3,2)] if kind==4 else [(3,1),(4,1),(5,2)])
    extras=[(a,b,c) for a,b in extra_seeds for c in (0,1,2,3,4)]
    seen_extra=set(base)
    cases=[(None,())]
    for e in extras:
        O=orbit(kind,e)
        if O not in seen_extra:
            cases.append((e,O)); seen_extra.add(O)
    tested=Counter(); simsizes=Counter(); disposition=Counter(); satcounts=Counter()
    profiles=defaultdict(set); parents=[]; nice=[]
    def record(chosen,n,h,orbs,labels):
        simsizes[n]+=1
        w=sum((m-1)*v for m,v in h)
        disc=(n-1)**2-4*(w-n+1)
        key=tuple(labels[i] for i in chosen)
        A=tuple(sorted(x for i in chosen for x in orbs[i]))
        F=flat_masks(A)
        assert tuple(sorted(Counter(L.bit_count() for L in F).items()))==h
        mod=any(all(L&M for M in F) for L in F)
        if not mod:
            parents.append((n,h,key,frozenset(A)))
        if n>31: return
        if disc<0 or isqrt(disc)**2!=disc or (n-1-isqrt(disc))%2:
            disposition["nonsplit"]+=1; return
        a=(n-1-isqrt(disc))//2; b=n-1-a
        if a<7: disposition["small root"]+=1; return
        if mod: disposition["modular"]+=1; return
        disposition["test all singletons"]+=1
        outcomes=Counter()
        for p in range(n):
            result,cert=coloring(F,n,p)
            outcomes[result]+=1; satcounts[result]+=1
            if cert is not None:
                assert sorted(map(len,cert[1:]))==[a,b]
                nice.append((key,cert))
        profiles[n,a,b,h].add(tuple(sorted(outcomes.items())))
    for extra,O in cases:
        orbs=base+([O] if O else [])
        labels=seeds+([extra] if O else [])
        A=[x for o in orbs for x in o]
        assert len(set(A))==len(A)
        masks=flat_masks(A); om=[]; start=0
        for o in orbs:
            om.append(((1<<len(o))-1)<<start); start+=len(o)
        # Crossings with identical orbit-incidence vectors contribute
        # identically for every support in this batch.
        classes=Counter(tuple((L&s).bit_count() for s in om) for L in masks)
        mat=np.array(list(classes),dtype=np.int16).T.copy()
        weights=np.array(list(classes.values()),dtype=np.int32)
        val=np.array([0,0]+[3-i for i in range(2,len(A)+1)],dtype=np.int16)
        l=len(base); ns=[len(o) for o in base]
        suffix=[sum(ns[i:]) for i in range(l+1)]
        def visit(i,n,v,chosen):
            if n>37 or n+suffix[i]<20: return
            if i==l:
                tested[n]+=1
                if int(val[v]@weights)!=3: return
                h=tuple((int(m),int(weights[v==m].sum())) for m in np.unique(v) if m>=2)
                record(chosen,n,h,orbs,labels); return
            visit(i+1,n,v,chosen)
            if n+ns[i]<=37: visit(i+1,n+ns[i],v+mat[i],chosen+(i,))
        visit(0,len(O),mat[-1].copy() if O else np.zeros(len(weights),dtype=np.int16),
              (l,) if O else ())
    print("D",kind,"supports tested 20-31 / 32-37:",
          sum(v for n,v in tested.items() if n<=31),sum(v for n,v in tested.items() if n>31),
          "simplicial by n:",sorted(simsizes.items()),flush=True)
    print("20-31 sieve:",dict(disposition),"singleton decisions:",dict(satcounts),flush=True)
    for k,outcomes in sorted(profiles.items()): print("nonmodular root survivor",k,sorted(outcomes))
    for k,cert in nice: print("NICE; orbit seeds and partition of sorted normals:",k,cert,flush=True)
    # List inclusion-maximal nonmodular parents, sampling one per (n,h).
    maximal=[]; printed=set()
    for n,h,key,A in sorted(parents,key=lambda x:-x[0]):
        if any(A<=Q for Q in maximal): continue
        maximal.append(A)
        if (n,h) not in printed:
            printed.add((n,h))
            print("parent",kind,n,h,"seeds",key)
    print("maximal nonmodular supports:",len(maximal),flush=True)
for kind in (6,4): test(kind)
```
