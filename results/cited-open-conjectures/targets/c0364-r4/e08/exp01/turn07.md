```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import numpy as np

# At the midpoint y=tau-1_F/2, only four eigenvalues are half-integral.
# A tight Horn inequality supplies a common reducing subspace of a
# Hermitian realization A+B=Y. Intersections of two such subspaces
# also reduce A and B, so the trace of Y on the intersection is integral.
# The four marked eigenvalues are simple. Hence each tight marked mask,
# and the intersection of any two tight marked masks, has even size.
F=15
pairs4=[s for s in range(16) if s.bit_count()==2]
def shift2(s,z):
    return s.bit_count()-2*(s&z).bit_count()

# A nontight Horn inequality at y has slack at least 1/2 or 1,
# according to the parity of the number of marked indices it contains.
for s in range(16):
    slack2=1 if s.bit_count()%2 else 2
    assert all(shift2(s,z)<=slack2 for z in pairs4)
assert all(shift2(s,z)==0 for s in (0,15) for z in pairs4)
types=Counter()
for flags in range(64):
    active=[s for j,s in enumerate(pairs4) if flags>>j&1]
    if any((u&v).bit_count()%2 for u,v in combinations(active,2)):
        continue
    survives=[z for z in pairs4 if all(shift2(s,z)<=0 for s in active)]
    types[len(survives)]+=1
print("universal active-mask families by number of positive integral roundings:",
      dict(sorted(types.items())),flush=True)
assert types=={4:3,5:6,6:1}

# Independently audit the rounding claim on actual Pieri channels.
def sums(p):
    s=[0]
    for v in p: s += [z+v for z in s]
    return np.array(s,dtype=np.int32)
H={1:[]}
for m in range(2,9):
    h=[]
    for k in range(1,m):
        S=[]
        for I in combinations(range(m),k):
            p=tuple(I[j]-j for j in reversed(range(k)))
            S.append((sum(1<<i for i in I),sum(p),sums(p)))
        by=defaultdict(list)
        for K,d,z in S: by[d].append((K,z))
        for I,a,x in S:
            for J,b,y in S:
                for K,z in by[a+b]:
                    if all(z[w]<=x[u]+y[v] for u,v,w in H[k]):
                        h.append((I,J,K))
    H[m]=h
I,J,K=np.array(H[8]).T
pad=lambda p:p+(0,)*(8-len(p))
def parts(n,k,w):
    if k==1:
        if 0<=n<=w: yield (n,)
    else:
        for i in range(min(n,w),(n+k-1)//k-1,-1):
            for p in parts(n-i,k-1,i): yield (i,)+p
def dec(t,rows,m=1):
    p=[m*v for v in t]
    for i in rows: p[i]-=1
    return tuple(p)
def lr(b,a,t):
    b=pad(b)
    if sum(t)!=sum(b)+sum(a) or any(x>y for x,y in zip(b,t)):
        return 0
    @lru_cache(None)
    def row(i,used,prev):
        if i==8: return int(used==a)
        def fill(j,rem,col,x):
            if j==len(a):
                if rem: return 0
                return row(i+1,tuple(u+v for u,v in zip(used,x)),x)
            hi=min(rem,col,a[j]-used[j])
            if j: hi=min(hi,used[j-1]-used[j])
            lo=rem if j==len(a)-1 else 0
            return sum(fill(j+1,rem-v,col-v+prev[j],x+(v,))
                       for v in range(lo,hi+1))
        return fill(0,t[i]-b[i],b[i-1]-b[i] if i else sum(t),())
    return row(0,(0,)*len(a),(0,)*len(a))
assert lr((2,1),(2,1),pad((3,2,1)))==2

sample={
  (1,1): [((4,2,1),(5,3,1)),((5,3,1),(6,4,2)),
          ((7,4,2),(5,3,2)),((8,5,2),(7,4,1))],
  (2,): [((4,2,1),(5,3,2,1)),((5,3,1),(6,4,2,1)),
         ((7,4,2),(5,3,2,2)),((8,5,2),(7,4,3,1))]
}
for C,blocks in sample.items():
    hist=Counter()
    best=None
    for a,b in blocks:
        r=len(a)+len(b)
        l=(b[0]+C[0],)*len(a)+(b[0],)*len(C)+(0,)*len(b)
        nu=tuple(x+v for x,v in zip(l,a+C+b))
        sa,sb,sl,sn=map(sums,(pad(a),pad(b),l,nu))
        upper=np.full(256,10000,dtype=int)
        lower=np.full(256,-10000,dtype=int)
        np.minimum.at(upper,K,sa[I]+sb[J])
        np.maximum.at(lower,J,sn[K]-sl[I])
        for tt in parts(sum(a)+sum(b)+2,r,a[0]+b[0]+C[0]):
            t=pad(tt)
            corners=[i for i in range(r) if t[i]>t[i+1]]
            if len(corners)<4: continue
            spreads=(l[0]-l[-1],t[0]-t[-1],nu[0]-nu[-1])
            if min(spreads)<4 or max(spreads)<7: continue
            st=sums(t)
            if np.any(st<=lower): continue
            needs=st-upper
            if max(needs)>2: continue
            deficient=[(int(u),int(needs[u])) for u in np.flatnonzero(needs>0)]
            for f in combinations(corners,4):
                mask=sum(1<<i for i in f)
                if any((u&mask).bit_count()<2*d for u,d in deficient): continue
                zall=list(combinations(f,2))
                ok=[z for z in zall
                    if all((bool(u&(1<<z[0]))+bool(u&(1<<z[1])))>=d
                           for u,d in deficient)]
                hist[len(ok)]+=1
                assert len(ok)>=4
                if best is None or len(ok)<best[0]:
                    tab=[(z,lr(b,a,dec(t,z))) for z in zall]
                    middle=lr(tuple(2*v for v in b),tuple(2*v for v in a),dec(t,f,2))
                    assert middle>0 and [z for z,h in tab if h]==ok
                    best=(len(ok),a,C,b,t,f,middle,tab)
    print("C",C,"eligible feasible midpoints by number of positive pair channels",
          dict(sorted(hist.items())),"minimum control (count,A,C,B,tau,F,doubled inner LR,base pair table)",
          best,flush=True)
```
