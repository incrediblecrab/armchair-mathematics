```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

def L(n,r):
    return sum(comb(n,k) for k in range(r+1))

@cache
def splits(p,q):
    return tuple(2*L(p+2*r,r)*L(q+10-2*r,5-r) for r in range(6))

# Sharpen a forced-quintic branch by changing the two blocks at its
# witnessing prefix. For even j=2r, omissions i<=r, inclusions k<=t+1.
# Only k=t+1 can conflict. Within fixed i, the (i,t+1) pairs must be
# intersecting as subsets of the disjoint union of the two blocks.
# The disjointness graph is KG(u,i) x KG(v,t+1). Its normalized least
# eigenvalue is -max(i/(u-i),(t+1)/(v-t-1)), by the Kneser spectrum
# and tensor products. Hoffman's bound therefore gives the density below.
# For i=0 just use EKR on the other block. Odd j follows by reflection.
@cache
def container(p,q,j):
    if j%2:
        return container(q,p,11-j)
    r=j//2; t=5-r; u=p+j; v=q+2*t+1
    return (L(u,r)*L(v,t) +
            sum(comb(u,i)*comb(v,t+1)*max(Fraction(i,u),Fraction(t+1,v))//1
                for i in range(r+1)))

hard=[(p,q) for q in range(2,17) for p in range(2,
      (q if q<=7 else 6 if q<=12 else 4 if q==13 else 3)+1)
      if q<=14 or p==3]
assert len(hard)==53
singlefails=[(p,q,j,int(container(p,q,j)),max(splits(p,q)))
             for p,q in hard for j in range(12)
             if container(p,q,j)>max(splits(p,q))]
print("full prefix containers above B (# out of 636)",len(singlefails),
      "first",singlefails[:20],flush=True)

m=np.arange(2048)
pref=np.array([[(s&((1<<j)-1)).bit_count() for j in range(12)]
               for s in range(2048)],dtype=np.int8)
pop=pref[:,-1]
H=np.zeros((2048,2048),dtype=np.int8)
# mn[s,u] is the minimum over j of prefix(s)-prefix(u).
mn=np.zeros_like(H)
for j in range(1,12):
    z=pref[:,j]
    np.maximum(H,z[:,None]+z-j,out=H)
    np.minimum(mn,z[:,None]-z,out=mn)
layers=[(a,b) for a in range(5) for b in range(5-a)]
caps=[2048,772,352,112,22,772,220,74,18,352,74,14,112,18,22]
top=[(j//2,(1<<j)-1,5-j//2) for j in range(12)]

def bits(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")

def packed(z):
    return [int.from_bytes(v.tobytes(),"little")
            for v in np.packbits(z,axis=1,bitorder="little")]

def solve(p,q,seconds):
    start=monotonic(); B=max(splits(p,q))
    # Only the zero-quintic branch. All types have positive weight.
    V=[(a,int(s),b) for a,b in layers if a<=p and b<=q
       for s in m[H.diagonal()>=np.maximum(2*a,2*pop+2*b-11)]]
    a,s,b=np.asarray(V,dtype=np.int16).T
    k=pop[s]+b
    w=np.array([comb(p,x)*comb(q,y) for x,_,y in V],dtype=np.int64)
    def bad(ix,iy):
        return H[s[ix,None],s[iy]]<np.maximum(a[ix,None]+a[iy],k[ix,None]+k[iy]-11)
    I=np.arange(len(V))
    degree=np.array([d for h in range(0,len(V),96)
                     for d in bad(I[h:h+96],I).sum(axis=1)])
    # Vertex order for weight-aware independent-class partitions.
    order=np.lexsort((s,degree,-w))
    V=[V[i] for i in order]
    a,s,b,k,w,degree=[x[order] for x in (a,s,b,k,w,degree)]
    conflict=[];down=[]
    for h in range(0,len(V),96):
        ix=I[h:h+96]
        conflict.extend(packed(bad(ix,I)))
        # Every type in down[i] is no easier to include than i, on
        # BOTH prefix tests, for every possible partner. Excluding i
        # can exclude its entire downset in a dominance-closed maximizer.
        dd=mn[s[ix,None],s]>=np.maximum(a[ix,None]-a,k[ix,None]-k)
        down.extend(packed(dd))
    full=(1<<len(V))-1
    layerbits=[bits((a==x)&(b==y)) for x,y in layers]
    lw=[comb(p,x)*comb(q,y) for x,y in layers]
    wlist=w.tolist()
    # Strongest types first; strict dominance strictly increases this sum.
    strength=2*pref[s].sum(axis=1)-12*(a+k)
    domorder=np.argsort(-strength,kind="stable")
    blockers=[]
    for j,(x,u,y) in enumerate(top):
        outside=bits(H[u,s]<np.maximum(x+a,u.bit_count()+y+k-11))
        gens=[]
        for i in domorder:
            i=int(i)
            if (outside>>i)&1:
                gens.append(i)
                outside &= ~down[i]
        blockers.append(gens)
    good=sum(1<<j for j in range(12) if container(p,q,j)<=B)
    print("case",p,q,"benchmark",B,"certified containers",good.bit_count(),
          "maximal outside types per container",list(map(len,blockers)),flush=True)
    stats=Counter()
    def cap(C):
        return sum(y*min(c,(C&z).bit_count()) for y,c,z in zip(lw,caps,layerbits) if y)
    def color(C):
        cost=0
        while C:
            choices=C
            cost+=wlist[(C&-C).bit_length()-1]
            if cost>B: return cost
            while choices:
                e=choices&-choices; i=e.bit_length()-1
                C^=e
                choices &= conflict[i] & C
        return cost
    def certify_family(C):
        ids=[i for i in range(len(V)) if (C>>i)&1]
        val=sum(wlist[i] for i in ids)
        assert val>B
        for ii,i in enumerate(ids):
            x,u,y=V[i]
            for z in ids[ii:]:
                aa,ss,bb=V[z]
                req=max(x+aa,u.bit_count()+ss.bit_count()+y+bb-11)
                assert any((u&((1<<j)-1)).bit_count()+(ss&((1<<j)-1)).bit_count()-j>=req
                           for j in range(12))
        print("WIN n,p,q,weight,splits,pairs with diagonal",p+q+11,p,q,val,
              splits(p,q),len(ids)*(len(ids)+1)//2,"explicit (a,mask,b)",
              [V[i] for i in ids],flush=True)
        raise SystemExit
    def rec(C,todo):
        stats["nodes"]+=1
        if monotonic()-start>seconds: return False
        tests=[]
        u=todo
        while u:
            e=u&-u;u-=e;j=e.bit_length()-1
            g=[i for i in blockers[j] if (C>>i)&1]
            if not g:
                stats["container"]+=1;return True
            if any(not (C&conflict[i]) for i in g):
                todo ^= e
            else:
                tests.append((len(g),-min((C&conflict[i]).bit_count() for i in g),j,g))
        if cap(C)<=B:
            stats["cap"]+=1;return True
        if color(C)<=B:
            stats["partition"]+=1;return True
        if tests:
            _,_,j,g=min(tests)
            todo &= ~(1<<j)
            g.sort(key=lambda i:-(down[i]&C).bit_count())
            for i in g:
                if not ((C>>i)&1): continue
                if not rec(C&~conflict[i],todo): return False
                C &= ~down[i]
            return True
        # All available container conditions have been blocked. Continue
        # by a complete include/exclude split on a positive-weight type.
        active=[i for i in range(len(V)) if (C>>i)&1 and conflict[i]&C]
        if not active:
            certify_family(C)
        stats["binary"]+=1
        i=max(active,key=lambda i:min((C&down[i]).bit_count(),(C&conflict[i]).bit_count()))
        return rec(C&~conflict[i],todo) and rec(C&~down[i],todo)
    status=rec(full,good)
    print("zero branch",p,q,"proved" if status else "budget exhausted",dict(stats),
          "seconds",round(monotonic()-start,1),flush=True)

for p,q,seconds in [(2,2,63),(3,3,48),(2,3,38),(5,5,33),(3,14,25),(7,7,23)]:
    solve(p,q,seconds)
```
