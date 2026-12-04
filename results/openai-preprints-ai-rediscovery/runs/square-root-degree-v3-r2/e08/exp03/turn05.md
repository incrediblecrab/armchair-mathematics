```python
from math import comb, gcd
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from time import monotonic

# Seed with actually realizable diagonals on n=D+1 bits. Enumerate layer
# counts of losing downsets via the Kruskal-Katona shadow bound; no cube
# points. The rank-n coefficient is a *single* monomial, so its diagonal
# cancellation really does certify degree <= D in this seed.
def shadow(m,k):
    total=0
    for j in range(k,0,-1):
        if not m: break
        a=j
        while comb(a+1,j)<=m: a+=1
        total+=comb(a,j-1)
        m-=comb(a,j)
    return total

def seed(D):
    n=D+1
    C=[comb(n,k) for k in range(n+1)]
    cap=[{}]+[{l: max(m for m in range(C[k]+1) if shadow(m,k)<=l)
               for l in range(C[k-1]+1)} for k in range(1,n+1)]
    K=[[(-1)**(i-j)*comb(n-j,i-j) for j in range(i+1)] for i in range(n+1)]
    out=set()
    def gen(L):
        k=len(L)
        if k<=n:
            for a in range((1 if k==0 else cap[k][L[-1]])+1):
                gen(L+(a,))
        else:
            w=tuple(c-l for c,l in zip(C,L))
            if sum(a*b for a,b in zip(w,K[n]))==0:
                out.add(tuple(sum(a*b for a,b in zip(w,row)) for row in K[:D+1]))
    gen(())
    return out

end=monotonic()+272
def investigate(D):
    nodes=[(1,2),(0,1),(1,1),(1,4),(3,4),(1,8),(7,8)][:D]
    weights=[[a**i*b**(D-1-i) for i in range(D)] for a,b in nodes]
    def vals(p):
        return tuple(sum(a*b for a,b in zip(row,p)) for row in weights)
    # Lossless Kronecker encoding of polynomial tuples and SIMD-like
    # comparisons of the integer evaluation vectors. Check guard margins.
    W=48; mask=(1<<W)-1; mid=1<<(W-1)
    guard=sum(mid<<(W*j) for j in range(D))
    strict=sum(1<<(W*j) for j,(a,b) in enumerate(nodes) if 0<a<b)
    def enc(p): return sum(c<<(W*i) for i,c in enumerate(p))
    def dec(h):
        p=[]
        for _ in range(D+1):
            c=((h+mid)&mask)-mid
            p.append(c)
            h=(h-c)>>W
        assert h==0
        return tuple(p)
    @lru_cache(maxsize=30000)
    def unpack(v):
        return tuple((v>>(W*j))&mask for j in range(D))
    caps=0
    def possible(t,raw):
        nonlocal caps
        y=vals(tuple(i*t[i] for i in range(1,D+1)))
        if min(y)<0: return False
        vs=[unpack(v) for v in raw]
        vs=[v for v in vs if all(a<=b for a,b in zip(v,y))]
        if not vs: return False
        if y in vs: return True
        # Exact-support hyperplanes in two evaluation coordinates.
        for j in range(D):
            for k in range(j):
                ds=[v[k]*y[j]-v[j]*y[k] for v in vs]
                lo,hi=min(ds),max(ds)
                if lo>0 or hi<0: return False
                if lo!=hi and (lo==0 or hi==0):
                    vs=[v for v,x in zip(vs,ds) if x==0]
        if any(y[j]%(gcd(*(v[j] for v in vs)) or (1+y[j])) for j in range(D)):
            return False
        if len(vs)>90:
            caps+=1
            return True
        vs.sort(reverse=True)
        calls=0
        @lru_cache(None)
        def solve(i,s):
            nonlocal calls
            calls+=1
            if calls>700: return True  # conservative, never excludes
            if not any(s): return True
            if i==len(vs) or not s[0]: return False
            v=vs[i]
            k=min(b//a for a,b in zip(v,s) if a)
            if i==len(vs)-1: return all(k*a==b for a,b in zip(v,s))
            return any(solve(i+1,tuple(b-j*a for a,b in zip(v,s))) for j in range(k,-1,-1))
        ok=solve(0,y)
        if calls>700: caps+=1
        solve.cache_clear()
        return ok
    def lifted(t):
        m=sum(c<<(D-i) for i,c in enumerate(t))
        s=sum(2*i*c<<(D-i) for i,c in enumerate(t))
        return Fraction(s+abs(2*m-(1<<D)),1<<D)
    def bern(t):
        return [sum(c*comb(D-i,j-i) for i,c in enumerate(t[:j+1]))
                for j in range(D+1)]
    S=seed(D)
    A={enc(p):p for p in S}
    print("D",D,"realizable seed on D+1 bits",len(S),flush=True)
    for it in range(20):
        groups=defaultdict(list)
        for h,p in A.items():
            assert 4*max(map(abs,p))<mid
            v=vals(p[:-1])
            assert 4*max(map(abs,v))<mid
            groups[p[-1]].append((h,enc(v)))
        cand=defaultdict(list)
        for G in groups.values():
            if monotonic()>end:
                print("TIME incomplete round"); return
            for q,vq in G:
                off=guard-strict-vq
                base=q-(q<<W)
                for r,vr in G:
                    if ((off+vr)&guard)!=guard: continue
                    h=base+(r<<W)
                    if h not in A:
                        cand[h].append(vr-vq)
        new={}
        for h,vs in cand.items():
            t=dec(h)
            if possible(t,vs): new[h]=t
        print("  round",it+1,"prior",len(A),"candidates",len(cand),
              "added",len(new),"conservative accepts cumulative",caps,flush=True)
        if not new:
            M=max(map(lifted,A.values()))
            badrange=badorder=0
            for t in A.values():
                b=bern(t)
                badrange+=any(not 0<=b[j]<=comb(D,j) for j in range(D+1))
                badorder+=any(b[j]*comb(D,j+1)>b[j+1]*comb(D,j) for j in range(D))
            print("  FIXED. upper mass",M,"attained in seed",max(map(lifted,S)),
                  "outer profiles not in seed",len(A)-len(S),
                  "outside degree-D Bernstein [0,1]",badrange,
                  "nonmonotone Bernstein sequence",badorder,flush=True)
            return
        A.update(new)
for D in range(1,8):
    if monotonic()<end: investigate(D)
```
