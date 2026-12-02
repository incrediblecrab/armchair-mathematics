```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import permutations, combinations
from math import comb, prod
import numpy as np

# One full direction p, arbitrary spanning thin complement. The two
# restrictions AG(k,q) and B=(thin points plus p in Q) intersect at p.
# Flats are pairs of flats agreeing on p. Test a positive decomposition
# that does not require enumerating the thin subsets individually.
perms = list(permutations(range(4)))  # 0 denotes p, the smallest label
ALL = (1 << len(perms))-1
masks = {ALL}
for n in range(2,5):
    for S in combinations(range(4),n):
        for h in range(1,n):
            # For an element outside a fixed basis with support S,
            # the last-added member of S must be smaller than the element.
            ok = sum(1 << i for i,pi in enumerate(perms)
                     if max(S,key=pi.index) in S[:h])
            masks |= {m & ok for m in masks}
assert all(m & (1<<perms.index((3,2,1,0))) for m in masks)
print("single-full basis types (including potentially unrealizable types):",
      len(masks),"by #admissible basis orders:",sorted(Counter(m.bit_count() for m in masks).items()),
      flush=True)

@cache
def gb(q,n,j):
    if not 0<=j<=n: return 0
    if not j: return 1
    return gb(q,n-1,j-1)+q**j*gb(q,n-1,j)

def contained(q,a,old_p,b,new_p):
    # Number of old rank-a affine flats in a fixed rank-b affine flat.
    if a>b or old_p>new_p: return 0
    if a==0: return int(not old_p)
    through = gb(q,b-1,a-1)
    if old_p: return through
    return through*(q**(b-a)-new_p)

def generators(q,k):
    r=k+4
    deg=(r-1)//2
    # Extra headroom for the Boolean inclusion-exclusion. Only the final
    # basis contributions are unsigned.
    bits=(prod((q**i-1)//(q-1) for i in range(1,r+1))).bit_length()+32
    pack=1<<bits
    D=[1,1]
    for i in range(2,r+1): D.append(D[-1]-pack*D[-2])

    @cache
    def grid(j,skip):
        # j=step of p in the rank-four chain, skip=forbidden projected ranks.
        # Rank a affine flat and rank b quotient flat give rank a+b-[p present].
        A={}
        states=sorted((a+b-int(b>=j),a,b,int(b>=j))
                      for a in range(k+2) for b in range(5)
                      if not (b in (1,2,3) and skip & (1<<(b-1)))
                      and not (a==0 and b>=j) and not (a==k+1 and b<j))
        for rank,a,b,s in states:
            if not rank:
                A[rank,a,b,s]=1
                continue
            aug=chow=0
            for (prev,aa,bb,ss),v in A.items():
                if bb>b or prev>=rank: continue
                m=contained(q,aa,ss,a,s)
                if not m: continue
                c=rank-prev
                w=v*m*(1 if c%2 else -1)
                aug+=w*D[c]
                if rank==r: chow+=w*D[c-1]
            A[rank,a,b,s]=aug
            if rank==r: return chow
        raise AssertionError("missing top")

    single=[]
    for pi in perms:
        j=pi.index(0)+1
        desc=sum(1<<i for i in range(3) if pi[i]>pi[i+1])
        # Every projected partial flag has a unique maximal-chain extension
        # increasing in each omitted interval: it belongs to pi exactly
        # when all descents of pi occur among its retained internal ranks.
        single.append(sum((-1)**s.bit_count()*grid(j,s) for s in range(8) if not s&~desc))
    def unpack(v):
        a=[]
        for _ in range(deg+1):
            x=(v+pack//2)%pack-pack//2
            a.append(x); v=(v-x)//pack
        assert v==0
        return tuple(a)
    out={}
    for m in masks:
        p=unpack(sum(x for i,x in enumerate(single) if m>>i&1))
        assert all(x>0 for x in p)
        out[m]=p
    return out, list(map(unpack,single))

def common_cuts(polys):
    unique=set(polys)
    d=len(next(iter(unique)))-1
    lo=np.full(d,np.inf); hi=np.zeros(d)
    for p in unique:
        a=np.roots(np.array(p[::-1],dtype=float))
        if max(abs(a.imag))>1.e-6: return None
        a=np.sort(-a.real)
        lo=np.minimum(lo,a); hi=np.maximum(hi,a)
    cuts=[]; margins=[]
    for i in range(1,d):
        if hi[i-1]>=lo[i]: return None
        x=None
        for den in range(1,1025):
            num=int(np.floor(hi[i-1]*den))+1
            if num/den<lo[i]:
                x=Fraction(num,den); break
        if x is None: return None
        a,b=x.numerator,x.denominator
        m=min((-1)**i*sum(c*(-a)**h*b**(d-h) for h,c in enumerate(p)) for p in unique)
        if m<=0: return None
        cuts.append(str(x)); margins.append(m)
    return cuts,margins

for q in (3,2,5,7,11,101):
    failures=[]
    for k in range(2,13):
        gen,single=generators(q,k)
        cuts=common_cuts(gen.values())
        if cuts is None: failures.append(k+4)
        if q==3:
            print("F3 rank",k+4,"distinct basis polynomials",len(set(gen.values())),
                  "strict common (negative magnitudes, signed integer minima):",cuts,flush=True)
        if k==2:
            def ratio(p):
                a,b,c=p
                return Fraction(4*a*c,b*b)
            print("q",q,"rank 6 generator maximum R",max(map(ratio,gen.values())),
                  "seed = all admissible orders",gen[ALL],flush=True)
    print("q",q,"ranks with no strict common separator certificate:",failures,flush=True)
```
