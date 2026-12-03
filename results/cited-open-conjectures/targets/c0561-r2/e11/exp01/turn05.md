```python
from math import comb
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, maximum_flow

# Bound the bonus obtainable without an interior missing four-trace.
# F,E bound the numbers of four-probes missing the full and empty trace.
# If c complementary rank-4/5 pairs are selected, the 42-mode can pay on
# 126-b4-b5+c probes. Upgrading to an extreme missing mode adds 42 there,
# or 84 on a singly anchored probe. A doubly anchored probe cannot upgrade
# by an extreme mode. Other upgrades require an explicit interior trace.
A = np.arange(512, dtype=int)
r = np.array([int(a).bit_count() for a in A])
lt = ((A[:,None] & A[None,:]) == A[:,None]) & (A[:,None] != A[None,:])
inc = ~(lt | lt.T)
q, K, N, cutoff = 109, 15, 511, 4284

def width(P):
    m = maximum_bipartite_matching(csr_matrix(lt[np.ix_(P,P)]), perm_type="column")
    return len(P) - int(np.count_nonzero(m >= 0))

wr = [width(A[inc[(1<<j)-1]]) for j in range(10)]
print("width with one required member, by rank:", wr, flush=True)
assert all(wr[j]<q for j in (0,1,2,7,8,9))

@lru_cache(None)
def shadow(n,k):
    if n > comb(9,k):
        return 1000
    z = 0
    for i in range(k,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i) <= n:
            a += 1
        z += comb(a,i-1)
        n -= comb(a,i)
    return z

def deficits(b3,b4,b5,b6):
    # Union of B_i and the down-shadow from above is disjoint at rank i.
    d5 = b5+shadow(b6,6)
    d4 = b4+shadow(d5,5)
    d3 = b3+shadow(d4,4)
    return 126-d4,84-d3

profiles, gaps = [], []
for a in range(35):
    for d in range(35-a):  # exact LYM cut
        for b in range(q-a-d+1):
            c = q-a-b-d
            if max(b,c)>105:  # turn 3
                continue
            F,f = deficits(a,b,c,d)
            E,e = deficits(d,c,b,a)
            if min(F,E,f,e)>=0:
                profiles.append((a,b,c,d))
                gaps.append((F,E,f,e))
profiles, gaps = np.array(profiles),np.array(gaps)

def split(cells,*masks):
    for s in masks:
        cells = [v for u in cells for v in (u&s,u&~s) if v]
    return cells

def signature(s,t,cells):
    return tuple(((s&c).bit_count(),(t&c).bit_count()) for c in cells)

def kernel(P,cells):
    cache = {}
    out = []
    for av in P:
        a = int(av)
        key = tuple((a&c).bit_count() for c in cells)
        if key not in cache:
            cache[key] = width(P[inc[a,P]]) >= q
        if cache[key]:
            out.append(a)
    return np.array(out,dtype=int)

def root_bounds(P,U,V,triple):
    if len(P)<q or len(set((P&K).tolist()))<16:
        return None
    caps = np.bincount(r[P],minlength=10)[3:7]
    fixed = np.bincount(r[[U,V]],minlength=10)[3:7]
    ok = np.all((profiles<=caps)&(profiles>=fixed),axis=1)
    # Exact member oracle. With weights w(a), duplicating each element
    # w(a) times and using weighted Dilworth gives the capacitated flow.
    L = len(P)
    I,J = np.nonzero(lt[np.ix_(P,P)])
    row = np.r_[I, np.full(L,2*L), np.arange(L)+L]
    col = np.r_[J+L, np.arange(L), np.full(L,2*L+1)]
    def cut(w):
        nonlocal ok
        if not np.any(ok):
            return
        vals = w[r[P]-3]
        total = int(vals.sum())
        cap = csr_matrix((np.r_[np.full(len(I),total+1),vals,vals],(row,col)),
                         shape=(2*L+2,2*L+2))
        alpha = total-int(maximum_flow(cap,2*L,2*L+1).flow_value)
        ok &= (profiles@w<=alpha)
    for z in [(1,0,0,0),(0,0,0,1),(1,0,0,1),(0,1,0,0),(0,0,1,0),
              (1,1,0,0),(1,0,1,0),(0,1,-1,0),(2,1,-1,-2)]:
        for sign in (-1,1):
            v = np.array(z)*sign
            for scale,base in [(1,1),(1,3),(1,8),(2,1),(1,0)]:
                w = scale*v
                w += base-min(w)
                cut(w)

    if not np.any(ok):
        return None
    a,b,c,d = profiles[ok].T
    F,E,f,e = gaps[ok].T
    # Turn 4 ruled out every interior missing triple trace at these roots.
    # In the no-missing-triple branch set f=e=0. In a specified mode
    # branch the corresponding shadow deficit must be positive.
    viable = np.ones(len(a),dtype=bool)
    if triple is None:
        f,e = f*0,e*0
    elif triple[1]:
        viable &= f>=1
    else:
        viable &= e>=1
    if not viable.any():
        return None
    paircap = int(np.sum((r[P]==4)&np.isin(N^P,P)))
    cmax = np.minimum(np.minimum(b,c),paircap)
    # Maximize p+min(F,c-p)+min(E,b-p) exactly over 0<=p<=cmax.
    p = np.minimum(cmax,np.maximum(0,np.minimum(c-F,b-E)))
    extremeUB = 144*(f+e)+42*(126-b-c+p+F+E+np.minimum(F,c-p)+np.minimum(E,b-p))
    # Count distinct missing four-probes with NEITHER extreme trace missing.
    # Each can beat this bound by at most 84. Enforce >=11 missing fours.
    need = np.maximum.reduce([np.zeros(len(b),dtype=int),11-F-E,(cutoff-extremeUB)//84+1])
    need[~viable] = 10000
    i = int(np.argmin(need))
    return (int(need[i]),int(extremeUB[viable].max()),int(viable.sum()),
            tuple(int(x[i]) for x in (a,b,c,d,F,E,f,e)))

for sizes in [(0,1,3,1),(1,0,2,2),(0,1,4,0),(1,0,3,1)]:
    b,x,y,n = sizes
    U = K | (((1<<(b+x))-1)<<4)
    V = (((1<<b)-1)<<4) | (((1<<y)-1)<<(4+b+x))
    P = A[inc[U]&inc[V]&(A!=K)&(A!=(N^K))]
    cells = split([511],K,U,V)
    P = kernel(P,cells)
    print("root",sizes,"no missing triple: [required interior-only four-probes,",
          "extreme-only bonus UB, rank profiles, minimizing profile and F,E,f,e]",
          root_bounds(P,U,V,None),flush=True)
    rep = {}
    for sv in A[r==3]:
        s = int(sv)
        for t in (0,s):
            if (U&s)!=t and (V&s)!=t:
                rep.setdefault(signature(s,t,cells),(s,t))
    hist = Counter()
    weakest = None
    for s,t in rep.values():
        Q = P[(P&s)!=t]
        if width(Q)<q:
            hist["width"] += 1
            continue
        Q = kernel(Q,split(cells,s,t))
        ans = root_bounds(Q,U,V,(s,t))
        if ans is None:
            hist["support/profile"] += 1
            continue
        hist[ans[0]] += 1
        item = ans[0],-ans[1],s,t,ans
        if weakest is None or item<weakest:
            weakest = item
    print("  missing-triple orbits by required interior-only four-probes:",
          dict(hist),"weakest (S,T,result)",None if weakest is None else weakest[2:],
          flush=True)
```
