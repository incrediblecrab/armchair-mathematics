```python
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from random import Random
import numpy as np

def occupancy(m,d,j):
    # H=<all steps> has index d. Its quotient is cyclic since b_00 is
    # primitive. Common occupancies vanish in the quotient by sum_v a_sv=0;
    # adding d at the same label in each run preserves both quotient sums.
    L = ((m-1)//2,(m+1)//2)
    u = (m-d)//2
    c = (u//2,(u+1)//2)
    K = [[c[s]+d*(i==j) for i in range(4)] for s in range(2)]
    assert sum(map(sum,K))==2*m and all(0<=z<=L[s] for s in range(2) for z in K[s])
    return [[min(m-1,z*(L[s]-z)) for z in K[s]] for s in range(2)]

# For m>=27 and d a proper divisor, d<=m/3. In both runs,
# c_s >= (m-3)/6 and L_s-c_s >= (m-1)/4, so their product >=m-1.
# The three non-special directions per run generate all four by sum_v b_sv=0.
for m in (19,21,23,25,27):
    print("nonparallel universal occupancy:",m,
          [(d,min(w[s][1] for s in (0,1)))
           for d in range(1,m) if m%d==0 for w in [occupancy(m,d,0)]],flush=True)

def small_nonparallel(m):
    # Normalize b_10=(1,0) in the longer run. Its subgroup then has index
    # e=gcd(m,all its vertical steps). Check every long tuple, and every
    # projected short tuple in C_e, including those without a primitive lift.
    layer = (1<<(m*m))-1
    xm = [layer//((1<<m)-1)*((1<<(m-x))-1) for x in range(m)]
    def translate(D,x,y):
        if x:
            a = xm[x]
            D = ((D&a)<<x)|((D&(layer^a))>>(m-x))
        t = m*y
        return ((D<<t)&layer)|(D>>(m*m-t))
    def size(B,W):
        D = 1
        for (x,y),z in zip(B,W):
            h = 1
            while z:
                step = min(h,z)
                D |= translate(D,step*x%m,step*y%m)
                h += step
                z -= step
        return D.bit_count()
    @lru_cache(None)
    def widths(d,j):
        return occupancy(m,d,j)
    V = [(x,y) for x,y in product(range(m),repeat=2) if gcd(m,x,y)==1]
    sig = defaultdict(Counter)
    for (x,y),(u,v) in product(V,repeat=2):
        a,b = (-1-x-u)%m,(-y-v)%m
        if gcd(m,a,b)!=1: continue
        B = ((1,0),(x,y),(u,v),(a,b))
        e = gcd(m,y,v)
        for d in range(1,m):
            if e%d: continue
            mask = 0
            for j in range(4):
                W = widths(d,j)[1]
                # The diagonal is in the coefficient kernel: fewer than m
                # forbidden common translates guarantee a representative.
                if (sum(m-1-z for z in W)<m or W.count(m-1)>=3 or
                    (e==m and sum(W)>=m-1) or size(B,W)==m*m//e):
                    mask |= 1<<j
            sig[e,d][mask] += 1
    tested = missed = 0
    for (e,d),counts in sig.items():
        ss = Counter()
        for t in product(range(e),repeat=3):
            if gcd(e,*t)!=d: continue
            q = (*t,-sum(t)%e)
            mask = 0
            for j in range(4):
                R = {0}
                for x,z in zip(q,widths(d,j)[0]):
                    R = {(y+i*x)%e for y in R for i in range(min(e,z+1))}
                if len(R)==e//d: mask |= 1<<j
            ss[mask] += 1
        for a,na in counts.items():
            for b,nb in ss.items():
                tested += na*nb
                missed += na*nb*int(not (a&b))
    print("nonparallel m, (long tuple, projected short tuple) checks, unresolved:",
          m,tested,missed,flush=True)

for m in (9,15):
    small_nonparallel(m)

def patterns(m):
    L = [(m-1)//2]*4+[(m+1)//2]*4
    rng = Random(72700+m)
    C = set()
    for _ in range(110000):
        k = [rng.randrange(z+1) for z in L[:7]]
        k.append(2*m-sum(k))
        if not 0<=k[-1]<=L[-1]: continue
        lab = 0
        for i,z in enumerate(k):
            if z%2: lab ^= i%4
        if lab or sum(z*(h-z) for z,h in zip(k,L))<m-1: continue
        C.add(tuple((k[s+i]-k[s+3])%m for s in (0,4) for i in range(3)))
    C = sorted(C)
    rng.shuffle(C)
    # A nonprimitive normal often covers many tables in one check.
    C.sort(key=lambda c:-gcd(m,*c))
    return np.array(C[:4500],dtype=np.int16)

def tables(m):
    # Multiplication by a unit can normalize the first nonzero entry to
    # its gcd with m. For composite m this cover may repeat orbits.
    yield np.zeros((1,6),dtype=np.int16)
    for j in range(6):
        end = m**(5-j)
        for start in range(0,end,120000):
            t = np.arange(start,min(start+120000,end))
            A = np.zeros((len(t),6),dtype=np.int16)
            for i in range(j+1,6):
                A[:,i] = t%m
                t //= m
            for h in range(1,m):
                if m%h==0:
                    A[:,j] = h
                    yield A

def fallback(m,row):
    H = []
    for t in (row[:3],row[3:]):
        H.extend([*t,-sum(t)%m])
    D = np.full((2*m+1,4,m),-20000,dtype=np.int16)
    D[0,0,0] = 0
    for i,y in enumerate(H):
        L,v = (m-1)//2+i//4,i%4
        E = D.copy()
        for k in range(1,L+1):
            Q = D[:-k,np.arange(4)^(v if k%2 else 0),:]
            np.maximum(E[k:],np.roll(Q,k*y,axis=2)+k*(L-k),out=E[k:])
        D = E
    if D[-1,0,0]>=m-1: return "long width"
    if D[-2].min()>=m-1: return "short width"
    if H[:4]!=H[4:]: return "unresolved"
    # The disjoint bins now fill one horizontal line in each label.
    S = np.zeros((2*m+1,4,m,m),dtype=bool)
    S[0,0,0,0] = True
    for v,y in enumerate(H[:4]):
        for x in range(m):
            S[1:] |= np.roll(S[:-1,np.arange(4)^v,:,:],(x,y),axis=(2,3))
    if S[-1,0,0,0]: return "long point DP"
    if S[-2].all(): return "long free / full short point DP"
    return "unresolved"

for m in (9,15,21,23,25,27):
    C = patterns(m)
    stats = Counter()
    total = 0
    first = None
    for A in tables(m):
        total += len(A)
        for i,c in enumerate(C):
            if len(A)<40:
                if len(A):
                    A = A[np.all((A@C[i:].T)%m!=0,axis=1)]
                break
            A = A[(A@c)%m!=0]
        for row in A.tolist():
            result = fallback(m,row)
            stats[result] += 1
            if result=="unresolved" and first is None: first = row
    print("parallel m, normalized tables, fast long certificates, fallback, first unresolved:",
          m,total,total-sum(stats.values()),dict(stats),first,flush=True)
```
