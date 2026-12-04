```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from math import gcd, prod, isqrt, comb
from collections import Counter
from time import monotonic
import numpy as np

# Measure the coverage ceiling of the rank screen, separately from the
# 82,366 patterns already covered by complete rational-point certificates.
start = monotonic()
small = (2,3,5,7,11,13,17,19,23)

@lru_cache(maxsize=150000)
def factors(n):
    assert n > 0
    f = {}
    for p in small:
        if n == 1: break
        while n % p == 0:
            f[p] = f.get(p,0)+1
            n //= p
    assert n == 1
    return f

@lru_cache(None)
def char(n):
    return int(n < 0) | sum((v%2) << (1+small.index(p)) for p,v in factors(abs(n)).items())

def rat(a,b):
    d = gcd(a,b)*(1 if b>0 else -1)
    return a//d,b//d

def model(H):
    best = None
    for A in (H,H[::-1]):
        for i in range(6):
            J = A[i:]+A[:i]
            a,b,c = J[:3]
            u,v = b-c,b-a
            twist = char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            key = tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(twist,)
            if best is None or key<best: best=key
    return best

def affine(S):
    lo,hi = S[0],S[-1]
    d = gcd(*(h-lo for h in S))
    return min(tuple((h-lo)//d for h in S),tuple((hi-h)//d for h in reversed(S)))

ids={}; aff={}; raw={}; rep={}
for r in combinations(range(1,29),5):
    S=(0,)+r; H=affine(S)
    if H not in aff:
        key=model(H); k=ids.setdefault(key,len(ids)); aff[H]=k
        if k not in rep or (H[-1],H)<(rep[k][-1],rep[k]): rep[k]=H
    raw[S]=aff[H]
N,K=comb(28,6),len(ids)
assert (N,K,len(raw),len(aff))==(376740,48197,98280,48397)
def subs(P):
    return [raw[tuple(x-P[1] for x in P[1:])]]+[raw[P[:i]+P[i+1:]] for i in range(1,7)]
Pids=np.empty((N,7),dtype=np.int32)
for i,r in enumerate(combinations(range(1,29),6)): Pids[i]=subs((0,)+r)
Pids.sort(axis=1)
distinct=np.ones(Pids.shape,dtype=bool); distinct[:,1:]=Pids[:,1:]!=Pids[:,:-1]
cov=np.bincount(Pids[distinct],minlength=K)
del distinct

@lru_cache(maxsize=300000)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    if p==2:
        t=(z&-z).bit_length()-1; z>>=t
        return (t&1)|(((z-1)//2%2)<<1)|(((z*z-1)//8%2)<<2)
    v=0
    while z%p==0: z//=p; v^=1
    return v | (int(pow(z%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1

@lru_cache(None)
def linear_table(G,p):
    A=[sc(g,p) for g in G]
    return tuple(sum(hil(a,v,p)<<i for i,a in enumerate(A)) for v in range(8))

def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]

def ubound(H):
    fs=[factors(h) for h in H[1:]]
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    E=tuple(-c//h for h in H[1:])
    dif=[factors(abs(e-f)) for e,f in combinations(E,2)]
    S=tuple(sorted({2}.union(*dif))); G=(-1,)+S; m=len(G)
    rows={}; deficit=0
    for p in (0,)+S:
        B={}; dim=2 if not p else 6 if p==2 else 4
        for i,e in enumerate(E):
            V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
            V[i]=reduce(xor,V)
            ins(B,V[0]|(V[1]<<3)|(V[2]<<6)|(V[3]<<9)|(V[4]<<12))
            if len(B)==dim: break
        if p and len(B)<dim:
            depth=max(f.get(p,0) for f in dif)
            def probes():
                yield 0
                yield from range(-12,33)
                for k in range(depth+4):
                    pk=p**k
                    for e in E:
                        for u in range(1,max(9,2*p+1)):
                            if u%p:
                                yield e+pk*u
                                yield e-pk*u
            seen=set(E)
            for x in probes():
                if x in seen: continue
                seen.add(x)
                a,b,c0,d,e=(sc(x-h,p) for h in E)
                if not a^b^c0^d^e:
                    ins(B,a|(b<<3)|(c0<<6)|(d<<9)|(e<<12))
                    if len(B)==dim: break
        assert len(B)<=dim
        deficit+=dim-len(B)
        tab=linear_table(G,p)
        for t in B.values():
            e=t>>12
            ins(rows,tab[(t&7)^e] | (tab[((t>>3)&7)^e]<<m) |
                (tab[((t>>6)&7)^e]<<(2*m)) | (tab[((t>>9)&7)^e]<<(3*m)))
    ub=4*m-len(rows)-4
    assert ub>=0
    return ub,deficit

# Put the actual benchmark clusters first as a positive control. They are
# realizable at q=24, not counterexamples. Then screen by distinct coverage.
hits=tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
control=sorted({tuple(x-s[0] for x in s) for s in combinations(hits,7) if s[-1]-s[0]<=28})
control_ids={k for P in control for k in subs(P)}
order=sorted(rep,key=lambda k:(k not in control_ids,-int(cov[k]),rep[k][-1],rep[k]))
bounds=np.full(K,255,dtype=np.uint8)
hist=Counter(); deficits=Counter()
for i,k in enumerate(order):
    if monotonic()-start>265: break
    u,d=ubound(rep[k]); bounds[k]=u; hist[u]+=1; deficits[d]+=1
    if (i+1)%10000==0:
        print("Rank-screened:",i+1,"histogram:",dict(sorted(hist.items())),flush=True)

best=np.min(bounds[Pids],axis=1)
finished=np.all(bounds[Pids]!=255,axis=1)
eligible=best<=1
print("Projective classes screened / not screened:",sum(hist.values()),int(np.count_nonzero(bounds==255)))
print("Rank upper bounds and total local dimension deficits:",sorted(hist.items()),sorted(deficits.items()))
print("Seven-patterns with certified rank<=1 subset:",int(eligible.sum()))
print("Seven-patterns with all subsets screened but no rank<=1 certificate:",int((finished&~eligible).sum()))
print("Seven-patterns with no rank<=1 certificate and at least one subset still unscreened:",int((~finished&~eligible).sum()))
print("Minimum subset rank upper bound on fully screened patterns:",sorted(Counter(map(int,best[finished])).items()))
assert all(bounds[k]!=255 for k in control_ids)
print("Benchmark hits:",hits)
print("Benchmark seven-hit patterns, distinct subset classes:",len(control),len(control_ids))
print("Rank-bound histogram on benchmark subset classes:",sorted(Counter(int(bounds[k]) for k in control_ids).items()))
print("Minimum subset rank upper bound on benchmark seven-hit patterns:",
      sorted(Counter(min(int(bounds[k]) for k in subs(P)) for P in control).items()))
print("First benchmark cluster; its seven deletion bounds in order:",
      control[0],[int(bounds[k]) for k in subs(control[0])])
print("Benchmark classes eligible for rank-one Chabauty:",
      [(rep[k],int(bounds[k])) for k in sorted(control_ids,key=lambda k:rep[k]) if bounds[k]<=1][:30])
```
