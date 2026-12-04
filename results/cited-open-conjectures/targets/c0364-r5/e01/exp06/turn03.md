```python
from itertools import accumulate, islice
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Reuse the same hull test on all permutations of the six parts, identifying
# supports shared by permutations. Positive mu gaps select a strict chain
# of nonempty proper subsets S (the preimages of successive initial segments).
n = 6
seed = ((3,2,1,0,0,0),(2,1,1,0,0,0),(4,3,2,1,0,0))
ij = [(i,j) for j in range(2,n) for i in range(1,j)]
P = np.array([(6,7,8,8,9,10,8,9,10,10),
              (6,8,9,8,9,10,8,9,10,10),
              (7,8,9,8,9,10,8,9,10,10)])
zero = (0,)*n
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def plus(t,u):
    return tuple(add(a,b) for a,b in zip(t,u))
def slacks(t,x):
    L,U,V = [(0,*accumulate(a)) for a in t]
    H = {(0,j):L[j] for j in range(n+1)}
    H.update({(j,j):V[j] for j in range(n+1)})
    H.update({(i,n):L[n]+U[i] for i in range(n+1)})
    H.update(zip(ij,x))
    s = []
    for j in range(2,n+1):
        for i in range(1,j):
            s.extend((H[i,j]-H[i-1,j]-H[i,j-1]+H[i-1,j-1],
                      H[i-1,j-1]-H[i-1,j-2]-H[i,j]+H[i,j-1],
                      H[i,j-1]-H[i-1,j-1]-H[i+1,j]+H[i,j]))
    return np.array(s,dtype=int)

def hives(t):
    l,m,v = t
    L = (0,*accumulate(l))
    def rows(r,prev,used,h):
        if r==n:
            if used==m:
                yield h
            return
        width = v[r]-l[r]
        def fill(k,rem,row):
            if k==r+1:
                if rem==0:
                    u = add(used,row+(0,)*(n-len(row)))
                    j = r+1
                    extra = tuple(L[j]+sum(u[:i]) for i in range(1,j)) if j<n else ()
                    yield from rows(j,row,u,h+extra)
                return
            hi = min(rem,m[k]-used[k])
            if k:
                hi = min(hi,used[k-1]-used[k])
            if r:
                hi = min(hi,l[r-1]+sum(prev[:k])-l[r]-(width-rem))
            for z in range(rem if k==r else 0,hi+1):
                yield from fill(k+1,rem-z,row+(z,))
        yield from fill(0,width,())
    yield from rows(0,(),zero,())

def bitset(bools):
    return sum(1<<int(i) for i in np.flatnonzero(bools))
def bits(m):
    while m:
        k = m & -m
        yield k.bit_length()-1
        m ^= k

gen, shift, relaxed = [], [], []
for k in range(67):
    if k<5:
        a = tuple(int(i<=k) for i in range(n))
        w = b = zero
    else:
        S = k-4
        w = tuple((S>>i)&1 for i in range(n))
        b = tuple(sorted(w,reverse=True))
        a = tuple(sum(max(0,w[j+1]-w[j]) for j in range(i,n-1)) for i in range(n))
    t = (a,b,add(a,w))
    g = tuple(sum(a[:j])+min(i,sum(w[:j])) for i,j in ij)
    assert list(hives(t))==[g]
    sg = slacks(t,g)
    assert min(sg)>=0
    gen.append(t)
    shift.append(g)
    relaxed.append(bitset(sg>0))

sp = np.array([slacks(seed,p) for p in P])
A = np.array([sp[0]-slacks(seed,P[0]+e) for e in np.eye(10,dtype=int)]).T
common = bitset(np.all(sp==0,axis=0))
edges = [bitset((sp[k]>0)&(sp[(k+1)%3]==0)&(sp[(k+2)%3]==0)) for k in range(3)]

def rank_mod(C,p=101):
    C = C.copy()%p
    r = 0
    for j in range(C.shape[1]):
        hits = np.flatnonzero(C[r:,j])
        if len(hits):
            i = r+int(hits[0])
            C[[r,i]] = C[[i,r]]
            b = pow(int(C[r,j]),-1,p)
            C[r+1:] = (C[r+1:] - (C[r+1:,j:j+1]*b%p)*C[r])%p
            r += 1
    return r

@cache
def plane_cert(mask):
    C = A[list(bits(mask))]
    # Rank >= 8 is witnessed modulo 101. The two independent seed
    # directions in the kernel give rank <= 8 over Q.
    if rank_mod(C)!=8:
        return False
    res = linprog(np.ones(len(C)), A_eq=C.T, b_eq=np.zeros(10),
                  bounds=(1,None), method="highs")
    if not res.success:
        return False
    y = [Fraction(float(x)).limit_denominator(100000) for x in res.x]
    assert min(y)>=1
    assert all(sum(int(a)*b for a,b in zip(col,y))==0 for col in C.T)
    return True

@cache
def cert(R):
    # A strictly positive dependence forces every common retained row
    # tight. Then one retained supporting row for each edge suffices.
    return all(e & ~R for e in edges) and plane_cert(common & ~R)

def chains(prev=0,mask=0):
    yield mask
    for S in range(1,63):
        if S!=prev and (S&prev)==prev:
            yield from chains(S,mask | (1<<(4+S)))

supports = sorted((ch|a for ch in chains() for a in range(32)),key=int.bit_count)
assert len(supports)==len(set(supports))==149856
blocked = set()
good = Counter()
direct4 = Counter()
for mask in supports:
    ks = list(bits(mask))
    if any((mask^(1<<k)) in blocked for k in ks):
        blocked.add(mask)
        continue
    R = 0
    for k in ks:
        R |= relaxed[k]
    if cert(R):
        good[len(ks)] += 1
        continue
    t = seed
    g = (0,)*10
    for k in ks:
        t = plus(t,gen[k])
        g = add(g,shift[k])
    pts = list(islice(hives(t),4))
    assert len(pts)>=3 and all(min(slacks(t,x))>=0 for x in pts)
    if len(pts)==4:
        blocked.add(mask)
        direct4[len(ks)] += 1
    else:
        assert set(pts)=={add(p,g) for p in P}
        print("UNRESOLVED: run direct exact separation for this triple",
              t,"generator indices",ks,"points",pts,flush=True)
        break
else:
    print("All 720 permutations, distinct supports:",len(supports))
    print("Certified triangle for all positive multiplicities:",sum(good.values()),
          "by support size",sorted(good.items()))
    print("At least four for all positive multiplicities:",len(blocked))
    print("Minimal blocked supports by size (enumerated four integer hives):",
          sorted(direct4.items()))
    assert sum(good.values())+len(blocked)==len(supports)
print("Distinct relaxation masks tested:",cert.cache_info().currsize,
      "distinct common-row masks tested:",plane_cert.cache_info().currsize)
```
