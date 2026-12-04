```python
from pathlib import Path
import sys
work = Path("sparse67__n1dz0z0").resolve()
sys.path.insert(0, str(work))
engine = r'''
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from math import comb, isqrt
from sympy import primerange
from kernel import arrays, query

P = tuple(map(int, primerange(2, 8250)))
Q = 2147483647
FALLBACK = 12289
ZERO = (0,0,0,0)

def bands(N,d):
    i = bisect_right(P,N-d)
    return [(N-p,p) for p in reversed(P[max(0,i-3):i]) if 2*p>N]

def signed_row(N):
    w=[1]
    for k in range(N):
        w.append(w[-1]*(k-N)//(k+1))
    return w

def signs(N,nodes,cuts,holes):
    return tuple(-1 if cuts and ((i + holes*(2*k>N))&1) else 1
                 for i,k in enumerate(nodes))

def roots(s,h,lo,hi):
    if not h:
        return () if s==ZERO else None
    s0,s1,s2,s3=s
    if h==1:
        if not s0:
            return None
        u=s1*pow(s0,-1,Q)%Q
        if lo<=u<=hi and (s2-u*s1)%Q==0 and (s3-u*s2)%Q==0:
            return (u,)
        return None
    H=(s0*s2-s1*s1)%Q
    if not H:
        return None
    inv=pow(H,-1,Q)
    sm=(s0*s3-s1*s2)*inv%Q
    if not 2*lo+1<=sm<=2*hi-1:
        return None
    pr=(s1*s3-s2*s2)*inv%Q
    D=sm*sm-4*pr
    if D<=0:
        return None
    z=isqrt(D)
    if z*z!=D or (sm-z)&1:
        return None
    u,v=(sm-z)//2,(sm+z)//2
    return (u,v) if lo<=u<v<=hi else None

def search(N,m,cuts,trace=None):
    assert Q>N*N and FALLBACK>N and m in (6,7)
    w=signed_row(N)
    qcol=[tuple((v%Q)*pow(k,j,Q)%Q for j in range(4)) for k,v in enumerate(w)]
    @lru_cache(None)
    def residue(p,k):
        return w[k]%p
    count=Counter()
    hits=set()
    def finish(nodes,b):
        holes=m-len(nodes)
        count['prefix'+str(len(nodes))]+=1
        if trace is not None:
            trace.add((nodes,b))
        sg=signs(N,nodes,cuts,holes)
        s=tuple(-sum(e*qcol[k][j] for k,e in zip(nodes,sg))%Q for j in range(4))
        uv=roots(s,holes,b+1,N-b-1)
        if uv is None:
            return
        count['root'+str(holes)]+=1
        full=tuple(sorted(nodes+uv))
        ss=signs(N,full,cuts,0)
        if any(sum(e*qcol[k][j] for e,k in zip(ss,full))%Q for j in range(4)):
            return
        count['full_modQ']+=1
        if cuts:
            n=N+1
            original=signed_row(n)
            occupied=tuple(k for k in range(n+1) if bisect_right(full,k-1)&1)
        else:
            n=N
            original=w
            occupied=full
        cert=tuple(sum(original[k]*(2*k-n)**j for k in occupied) for j in range(4))
        if cert==ZERO:
            hits.add(full)
        else:
            count['nonzero_integer_certificate']+=1

    def stage(d,bs,i,old):
        b,p=bs[i]
        fallback=p==FALLBACK
        lo=d if i==0 else bs[i-1][0]+1
        ks=tuple(range(lo,b+1))+tuple(range(max(b+1,N-b),N-lo+1))
        if i==0:
            assert ks[0]==d
            ks=ks[1:]
        avail_inner=max(0,N-2*b-1)
        rlo=max(len(old),m-avail_inner,m if fallback else (2,4,5)[i])
        rhi=min(m,len(old)+len(ks))
        choices=[r for r in range(rlo,rhi+1)
                 if fallback or r>4 or (r%2==0 and d+p<=N-d)]
        if not choices:
            return
        arr=arrays(ks,[residue(p,k) for k in ks])
        left=sum(2*k<=N for k in old)
        os=signs(N,old,cuts,m-len(old))
        target=tuple(-sum(e*residue(p,k)*k**j for e,k in zip(os,old))%p
                     for j in range(4))
        for r in choices:
            # The native routine reuses its output buffer, so materialize before recursion.
            extensions=list(query(p,N,ks,arr,cuts,left,m-r,r-len(old),target))
            for extra in extensions:
                nodes=tuple(sorted(old+extra))
                if m-r<=2:
                    finish(nodes,b)
                else:
                    stage(d,bs,i+1,nodes)
    for d in range((N+1-m)//2+1):
        bs=bands(N,d)
        if len(bs)<3:
            bs.append((N//2,FALLBACK))
        stage(d,bs,0,(d,))
    return hits,count
'''
(work/"engine.py").write_text(engine)
from engine import *
from itertools import combinations
from random import Random
from time import monotonic

# Independently enumerate complete sets and derive exactly the prefixes which
# the Lucas stages should send to the two-node completion routine.
checked=Counter()
controls=[]
for N in range(5,16):
    w=signed_row(N)
    for m in (6,7):
        for cuts in (0,1):
            wanted=set()
            exact=set()
            for K in combinations(range(N+1),m):
                if K[0]>N-K[-1]:
                    continue
                d=K[0]
                z=[w[k]*(-1 if cuts and i&1 else 1) for i,k in enumerate(K)]
                mom=tuple(sum(a*k**j for a,k in zip(z,K)) for j in range(4))
                if mom==ZERO:
                    exact.add(K)
                for b,p in bands(N,d)+[(N//2,FALLBACK)]:
                    if any(x%p for x in mom):
                        break
                    active=tuple(k for k in K if min(k,N-k)<=b)
                    if len(active)>=m-2:
                        wanted.add((active,b))
                        break
            got=set()
            found,_=search(N,m,cuts,got)
            assert got==wanted and found==exact,(N,m,cuts,got^wanted,found^exact)
            checked['parameter triples']+=1
            checked['distinct terminal prefixes']+=len(got)
            controls.extend((N,m,cuts,k) for k in sorted(found))
rng=Random(67003)
for i in range(3000):
    u,v=sorted(rng.sample(range(8225),2))
    a=rng.randrange(1,Q)
    b=-a if i%2 else rng.randrange(1,Q)
    s=tuple((a*u**j+b*v**j)%Q for j in range(4))
    assert roots(s,2,0,8224)==(u,v)
print("prefix and exact-hit cross-check:",dict(checked),"controls:",controls,flush=True)
print("two-node recovery checks: 3000 (1500 forced zero mass sums)",flush=True)

for m in (6,7):
    for cuts in (0,1):
        n=8193
        t=monotonic()
        hits,c=search(n-cuts,m,cuts)
        print("n,m,cuts",n,m,cuts,"counts",dict(c),"hits",sorted(hits),
              "seconds",round(monotonic()-t,2),flush=True)
```

