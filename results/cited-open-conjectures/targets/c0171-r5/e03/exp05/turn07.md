```python
from collections import Counter, deque
from functools import lru_cache
from itertools import product, combinations
from math import isqrt
import numpy as np

# Arbitrary-length paths of independent bags with complete consecutive joins.
# Unlike rings, these can have gap close to zero. Test all independent
# witnesses, including asymmetric subsets, overlaps and unlimited copies.
Q = 10**9
INF = 10**17

@lru_cache(None)
def inv(p):
    t = isqrt(Q*Q//p)
    return t, t + (p*t*t != Q*Q)

@lru_cache(None)
def site(x,y,s,z,w,required):
    # Zero bags pad the ends. A witness hitting this bag meets at most
    # three consecutive bags. K bounds its degree even at an endpoint.
    K = max(x+y+s,y+s+z,s+z+w)
    d = y+z
    S = y*inv(x+s)[1]+z*inv(s+w)[1]
    a = inv(K)[0]
    base = s*(y*inv(d*(x+s))[0]+z*inv(d*(s+w))[0])//2
    def f(b):
        # If b>0, this vertex belongs to a designated size-b witness.
        # Overcharge each old-edge loss at both endpoints. All other
        # incidences cost at least 1/sqrt(K) before the old-end factor.
        C = S+(inv(b)[0]-a if b else 0)
        t = max(int(b>0),C//a-2*d)
        def value(u):
            return ((a*u+C)*inv(d+u)[0]-S*inv(d)[1])//Q if u else 0
        return min(value(t),value(t+1))
    v = f(0)
    extra = min(b*(f(b)-v) for b in range(1,s+1)) if required else 0
    return base+s*v+extra-Q//2  # charge relative to 1/2 per bag

def search(A):
    k = len(A)
    shape = (k,)*4
    W = np.array([site(*p,False) for p in product(A,repeat=5)],
                 dtype=np.int64).reshape((k,)*5)
    P = np.full((7,)+shape,INF,dtype=np.int64)
    end = np.empty((2,)+shape,dtype=np.int64)
    for I in np.ndindex(shape):
        a,b,c,d = (A[i] for i in I)
        rank = (a-1)*(b-1)+(b-1)*c+(c-1)*d
        left = site(0,0,a,b,c,True)+site(0,a,b,c,d,False)
        P[(slice(0,min(rank,5)+1),)+I] = left
        if max(a,b,c,d)>1:
            P[(6,)+I] = left
        for parity in (0,1):
            # For even length both ends need a witness; for odd length
            # one end suffices, taken on the left by reflection.
            end[(parity,)+I] = (site(a,b,c,d,0,False)+
                                  site(b,c,d,0,0,parity==0)-
                                  (Q if parity==0 else Q//2))
    inc = (np.array(A)[:,None]-1)*np.array(A)[None,:]
    hist = [P]
    best = {}
    fixed = False
    for L in range(5,81):
        # Indices 0..5 require old cycle rank >= index; 6 requires at
        # least one nonsingleton bag. Appending e after d adds (d-1)e
        # to rank. The DP exhausts all words without enumerating them.
        T = np.stack([np.where(row[...,None]==INF,INF,
                               row[...,None]+W).min(axis=0) for row in P])
        N = T.copy()
        for h in range(1,6):
            idx = np.broadcast_to(np.maximum(0,h-inc),shape)
            N[h] = np.take_along_axis(T[:6],idx[None,...],axis=0)[0]
        N[6,...,1:] = T[0,...,1:]
        fixed = np.array_equal(P,N)
        hist.append(N)
        P = N
        if L>=7:
            for h in (5,6):
                V = P[h]+end[L%2]
                I = np.unravel_index(int(V.argmin()),shape)
                score = int(V[I])
                key = h,L%2
                if key not in best or score<best[key][0]:
                    # Recover the specific word attaining the relaxed bound.
                    J = tuple(map(int,I))
                    word = list(J)
                    H = h
                    for length in range(L,4,-1):
                        b,c,d,e = J
                        prev = (0 if e else 6) if H==6 else max(0,H-int(inc[d,e]))
                        F = hist[length-5][prev]
                        times = F[:,b,c,d]+W[:,b,c,d,e]
                        a = int(times.argmin())
                        assert int(times[a]) == int(hist[length-4][(H,)+J])
                        J = (a,b,c,d)
                        word.insert(0,a)
                        H = prev
                    best[key] = score,tuple(A[i] for i in word)
        if fixed and L>=8:
            break
    print("alphabet",A,"last length",L,"exact fixed point",fixed,flush=True)
    for key,v in best.items():
        print(("old rank>=5" if key[0]==5 else "nonpath core"),
              ("odd" if key[1] else "even"),"gap lower bound / Q and word",v)
    return best

def explicit(sizes):
    # On a low-bound word, check actual radius and all degree products for
    # one endpoint witness per required end, plus one genuinely shared
    # witness. Do not equate the DP lower bound with an attained gap.
    L = len(sizes)
    bags = []
    g = []
    for s in sizes:
        bags.append(list(range(len(g),len(g)+s)))
        g.extend([] for _ in range(s))
    for B,C in zip(bags,bags[1:]):
        for u,v in product(B,C):
            g[u].append(v)
            g[v].append(u)
    n = len(g)
    left = bags[0]
    right = bags[-1]
    def attach(h,B):
        j = len(h)
        h.append(list(B))
        for v in B:
            h[v].append(j)
    def bfs(h,u):
        d = [-1]*len(h)
        q = deque([u])
        d[u] = 0
        while q:
            v = q.popleft()
            for w in h[v]:
                if d[w]<0:
                    d[w] = d[v]+1
                    q.append(w)
        return max(d)
    oldrad = min(bfs(g,u) for u in range(n))
    assert oldrad==L//2
    options = set()
    for i in range(L-2):
        X = bags[i]+bags[i+1]+bags[i+2]
        options.update(combinations(X,2))
        options.add(tuple(X))
        options.add(tuple(X[::2]))
    best = None
    for a in range(1,len(left)+1):
        for b in ([0] if L%2 else range(1,len(right)+1)):
            for B in options:
                if len(B)<2:
                    continue
                h = [row.copy() for row in g]
                attach(h,left[:a])
                if b:
                    attach(h,right[:b])
                attach(h,B)
                w = Counter(len(row)*len(h[v]) for u,row in enumerate(h)
                            for v in row if u<v)
                r = oldrad+1
                lo = sum(m*inv(p)[0] for p,m in w.items())-r*Q
                hi = sum(m*inv(p)[1] for p,m in w.items())-r*Q
                if best is None or hi<best[0]:
                    ee = [bfs(h,u) for u in range(len(h))]
                    assert min(ee)==r
                    best = hi,lo,(a,b,B),ee[n:],sorted(w.items())
    print("actual extension: word, old/new radius, (gap upper, gap lower,"
          " (left prefix size,right prefix size,extra B), new eccentricities,"
          " degree-product counts)",sizes,oldrad,oldrad+1,best,flush=True)

print("Denominator",Q,"; bounds apply to radius-raising extensions.")
print("Necessity: a middle bag's farthest vertices are in the opposite end"
      " (either end at odd length); a diameter-two B cannot straddle both."
      " Sufficiency: the designated end witnesses, or one and the far old"
      " endpoint at odd length, are 2*oldradius+1 apart.")
for A in (tuple(range(1,7)),tuple(range(1,11)),
          (1,2,3,4,8,16,32,64),(1,4,16,64,256)):
    best = search(A)
    if A==tuple(range(1,7)):
        for sizes in sorted({v[1] for v in best.values()}):
            explicit(sizes)
```
