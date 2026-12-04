```python
from itertools import product, permutations, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import time
import numpy as np

# Nonvertex ten-full-cell slice. Test whether the 80 terms alone, or the
# 80 terms plus just ONE of the five extras, force a 45-hit for EVERY
# additive C9^5 labelling. A certified single cell covers all completions
# using that cell, regardless of the positions of their other four terms.
start=time.monotonic()
rowmaps=[[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)]
         for p in permutations(range(4))]
orbits=Counter()
for c in combinations_with_replacement(range(16),6):
    if sum(m.bit_count() for m in c)!=10: continue
    key=min(tuple(sorted(f[m] for m in c)) for f in rowmaps)
    orbits[key]+=factorial(6)//prod(factorial(k) for k in Counter(c).values())
assert len(orbits)==353 and sum(orbits.values())==comb(24,10)

@lru_cache(maxsize=16384)
def comp(s,c):
    if not c: return ((),) if s==0 else ()
    return tuple((v,)+w for v in range(max(0,s-sum(c[1:])),min(s,c[0])+1)
                 for w in comp(s-v,c[1:]))
pw=[3**np.arange(n) for n in range(9)]
D=[np.arange(3**n)[:,None]//pw[n]%3 for n in range(9)]
N=[(-d%3)@w for d,w in zip(D,pw)]
@lru_cache(None)
def plus(n):
    return ((D[n][:,None]+D[n])%3)@pw[n]
@lru_cache(None)
def spaces(n,k):
    out=[]
    for piv in combinations(range(n),k):
        free=[(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product(range(3),repeat=len(free)):
            b=np.zeros((k,n),dtype=int)
            for i,j in enumerate(piv): b[i,j]=1
            for (i,j),v in zip(free,vals): b[i,j]=v
            out.append((D[k]@b%3)@pw[n])
    return np.array(out)
@lru_cache(None)
def groups(n,k):
    out=[]
    for W in spaces(n,k):
        co=plus(n)[:,W]
        reps=np.unique(co.min(1))
        out.append((W,reps,(1<<co).sum(1)))
    return out

@lru_cache(maxsize=8192)
def side(c,t):
    n=len(c)-1
    v=tuple(map(int,D[n][t])); v+=((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(c,v))),
               dtype=np.int16).reshape(-1,n+1)
    return (3*f+v).astype(np.int16),(f[:,:n]%3)@pw[n]

stats=Counter()
def certify(X):
    x=X[X.sum(1)>0][:,X.sum(0)>0]
    a,b=x.shape; nr,nc=a-1,b-1; n=nr+nc
    k=max(0,n-5); split=3**nr
    masks=np.array([[(m>>i)&1 for i in range(a)] for m in range(1,(1<<a)-1)],
                   dtype=np.int16).reshape(-1,a)
    cap=masks@x; rt=tuple(map(int,x.sum(1))); ct=tuple(map(int,x.sum(0)))
    def layer(t):
        rr,rid=side(rt,t%split); cc,cid=side(ct,t//split)
        needs=rr@masks.T
        ok=np.ones((len(cc),len(rr)),dtype=bool)
        for j,c in enumerate(cap):
            ok &= np.minimum(cc,c).sum(1)[:,None]>=needs[:,j]
        h=np.zeros(3**n,dtype=bool)
        h[(split*cid[:,None]+rid)[ok]]=True
        return h
    h=layer(0)
    if h[0]: return "divisible"
    if not k: return None
    bits=(h|h[N[n]]).reshape(-1,split)@(1<<np.arange(split))
    def kernels():
        for d in range(max(0,k-nr),min(k,nc)+1):
            for W,reps,masks0 in groups(nr,k-d):
                if bits[0]&masks0[0]: continue
                full=((bits[:,None]&masks0[reps])!=0).all(1)
                P=spaces(nc,d)
                for p in P[~full[P].any(1)]:
                    opts=[reps[(bits[p[3**i]]&masks0[reps])==0] for i in range(d)]
                    for v in product(*opts):
                        s=(D[d]@D[nr][np.array(v,dtype=int)]%3)@pw[nr]
                        if not (bits[p]&masks0[s]).any():
                            yield (split*p[:,None]+plus(nr)[s[:,None],W]).ravel()
    def add(u,v):
        return split*plus(nc)[u//split,v//split]+plus(nr)[u%split,v%split]
    cache={}; tested=0
    for K in kernels():
        tested+=1
        stats["kernels examined"]+=1
        if tested>36 or time.monotonic()-start>248: return None
        assert K[0]==0 and len(set(K))==3**k
        for t in sorted((int(t) for t in K if 0<t<N[n][t]),
                        key=lambda t:(t not in cache,-np.count_nonzero(D[n][t]),t)):
            if t not in cache:
                carry=int((-(D[n][t]!=0).astype(int)%3)@pw[n])
                cache[t]=layer(t)|layer(int(N[n][t]))[add(carry,N[n])]
            ht=cache[t]; z=np.flatnonzero(~ht)
            for u in K[1:]:
                if not len(z): break
                z=z[~ht[add(z,u)]]
            if not len(z): break
        else: return None
    return "lift" if tested else "ternary"

# First sweep ALL core orbits before refining the failures. Compute the
# number of uncovered completions from the number of unproved positions;
# no assumption of independence between certificates is involved.
hard=[]; cores=Counter(); covered=Counter(); ext=Counter()
def card(f,h):
    return comb(f,h)*comb(4,h-1) if f>=h else 0
for key,mult in sorted(orbits.items()):
    x=8*np.array([[(m>>i)&1 for m in key] for i in range(4)],dtype=np.int16)
    z=certify(x)
    cores[z]+=mult
    if z is None: hard.append((key,mult,x))
    else:
        for h in range(1,6): covered[h]+=mult*card(14,h)
print("core labelled counts by certificate",dict(cores),
      "unproved core orbits",len(hard),flush=True)

completed=0
for key,mult,x in sorted(hard,key=lambda v:-v[1]):
    if time.monotonic()-start>245: break
    tested=good=0
    for i,j in zip(*np.where(x==0)):
        if time.monotonic()-start>245: break
        y=x.copy(); y[i,j]=1
        z=certify(y)
        ext[z]+=1; tested+=1
        good+=int(z is not None)
    if tested==14: completed+=1
    for h in range(1,6): covered[h]+=mult*(card(14,h)-card(14-good,h))
print("one-extra tests by certificate",dict(ext),"completed hard core orbits",completed,
      "of",len(hard),"kernel accounting",dict(stats))
for h in range(1,6):
    total=comb(24,10)*card(14,h)
    print("support",10+h,"certified labelled tables",covered[h],"unproved",total-covered[h],
          "of",total)
```
