```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import reduce

# If twelve ordinary 6-blocks (or six ordinary 10-blocks) can be
# extracted, the 17- (or 29-) term test finishes. Classify how one
# previously extracted block can coexist with an extremal pair core.
for p in (3,5):
    P=range(p*p)
    A=[[p*((i//p+j//p)%p)+(i%p+j%p)%p for j in P] for i in P]
    N=[p*((-(i//p))%p)+(-(i%p))%p for i in P]
    def sm(t): return reduce(lambda x,y:A[x][y],t,0)
    aff=[tuple(p*((a*(i//p)+b*(i%p)+u)%p)+(c*(i//p)+d*(i%p)+v)%p for i in P)
         for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p
         for u,v in product(range(p),repeat=2)]
    def profiles(k,n):
        if not k:
            if not n: yield ()
            return
        for x in range(max(1,n-(k-1)*(p-1)),min(p-1,n-k+1)+1):
            for r in profiles(k-1,n-x): yield (x,)+r
    blocks=[t for t in combinations_with_replacement(P,p) if sm(t)==0]
    cores=[]; bases=[()]
    for k in range(1,len(P)+1):
        seen=set(); nxt=[]
        for b in bases:
            blocked=set(b)|{N[sm(q)] for q in combinations(b,p-1)}
            for x in P:
                if x in blocked: continue
                t=tuple(sorted(b+(x,)))
                m=sum(1<<j for j in t)
                if m in seen: continue
                seen.update(sum(1<<g[j] for j in t) for g in aff)
                nxt.append(t)
        bases=nxt
        if not bases: break
        for t in bases:
            if k*(p-1)<4*(p-1): continue
            idx={x:i for i,x in enumerate(t)}
            small=[tuple(Counter(q).items()) for q in combinations_with_replacement(range(k),p)
                   if sm(t[i] for i in q)==0]
            stab={tuple(idx[g[i]] for i in t) for g in aff if all(g[i] in idx for i in t)}
            unseen=set(profiles(k,4*(p-1)))
            while unseen:
                r=min(unseen)
                unseen.difference_update(tuple(r[i] for i in pi) for pi in stab)
                if not any(all(r[i]>=v for i,v in row) for row in small):
                    cores.append(tuple(x for x,c in zip(t,r) for _ in range(c)))
    print("p",p,"extremal pair-core orbits",len(cores),flush=True)
    for core in cores:
        cap=tuple(sorted(set(core)))
        assert len(cap)==4 and all(core.count(x)==p-1 for x in cap)
        # A core+B has two disjoint ordinary p-blocks iff some first
        # deletion leaves a nonextremal histogram. Compare directly with
        # all affine copies of all enumerated zero-free core profiles.
        def hist(v):
            c=Counter(v)
            return tuple(sorted(c.items()))
        allowed={hist(g[x] for x in z) for z in cores for g in aff}
        # A mixed p-block using just one outside term forces the other
        # p-1 terms of B to repair every deficient core multiplicity.
        # Enumerate all first deletions on the actual support instead
        # of relying on that shortcut.
        good=[]
        local={}
        for B in blocks:
            c=Counter(core+B)
            key=tuple(sorted(c))
            if key not in local:
                local[key]=[Counter(q) for q in combinations_with_replacement(key,p) if sm(q)==0]
            for d in local[key]:
                if all(c[x]>=v for x,v in d.items()):
                    rem=tuple((x,c[x]-d[x]) for x in key if c[x]!=d[x])
                    if rem not in allowed: break
            else:
                good.append(B)
        qm=p-2
        qholes=tuple(x for x in P if N[x] not in {sm(q) for q in combinations(core,qm)})
        print(" cap",cap,"allowed extracted blocks",good,
              "singleton-quad holes for an ordinary block",qholes,flush=True)
```
