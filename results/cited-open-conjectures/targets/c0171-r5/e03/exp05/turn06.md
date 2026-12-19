```python
from functools import lru_cache
from collections import Counter, deque
from math import isqrt
import numpy as np

# Even ring of L>=8 nonempty independent bags, complete joins only between
# consecutive bags. Every old vertex is a center of radius L/2, and its
# farthest old vertices form precisely the opposite bag. Thus a radius rise
# requires, in EACH bag, at least one witness supported only in that bag.
# Other witnesses are unrestricted: overlapping, repeated, or spanning bags.
Q = 10**9

@lru_cache(None)
def inv(p):
    t = isqrt(Q*Q//p)
    return t, t + (p*t*t != Q*Q)

@lru_cache(None)
def local(x,y,s,z,w):
    # Middle bag s. Every pair of bags hit by a witness is at cyclic
    # distance <=2. For L>=8 such bags lie in a consecutive triple.
    K = max(x+y+s,y+s+z,s+z+w)
    d = y+z
    S = y*inv(x+s)[1]+z*inv(s+w)[1]
    a = inv(K)[0]
    # Base contribution: half the incident old weights, summed over the bag.
    base = s*(y*inv(d*(x+s))[0]+z*inv(d*(s+w))[0])//2

    def minimum(b):
        # t future incidences at this vertex. If designated as one of the
        # b supports of a required witness, one incidence costs 1/sqrt(b)
        # instead of the relaxed 1/sqrt(K). Double-charging old-edge losses
        # gives a lower bound (the omitted cross term is nonnegative).
        tmin = int(b>0)
        C = S + (inv(b)[0]-a if b else 0)
        u = max(tmin,C//a-2*d)
        def val(t):
            if t==0:
                return 0
            return ((a*t+C)*inv(d+t)[0]-S*inv(d)[1])//Q
        # Exact integer minimizer of the lower function before outward
        # evaluation is floor/ceil(C/a-2d), clamped to the feasible range.
        return min(val(u),val(u+1))
    f = minimum(0)
    return base + s*f + min(b*(minimum(b)-f) for b in range(1,s+1))

def ring_check(alphabet):
    from itertools import product
    k = len(alphabet)
    W = np.fromiter((local(*p) for p in product(alphabet,repeat=5)),
                    dtype=np.int64,count=k**5).reshape((k,)*5)
    # Integer potential certificate on length-four words. A successful
    # potential proves sum(local) >= L*target on EVERY cyclic word,
    # including aperiodic words of arbitrarily large length.
    print("alphabet",alphabet,"smallest individual local bound",int(W.min()),flush=True)
    for num,den in ((5,8),(3,4),(4,5),(7,8)):
        T = Q*num//den
        E = W-T
        P = np.zeros((k,)*4,dtype=np.int64)
        certified = False
        for it in range(80):
            H = np.minimum(P,(P[...,None]+E).min(axis=0))
            if np.array_equal(P,H):
                slack = E+P[...,None]-P[None,...]
                assert int(slack.min())>=0
                print("  certified R >=",f"{num}L/{den}","passes",it+1,
                      "potential range",int(P.min()),int(P.max()),flush=True)
                certified = True
                break
            P = H
        if not certified:
            print("  no potential found at",f"{num}/{den}",flush=True)
            break

def explicit(sizes):
    bags=[]
    g=[]
    for s in sizes:
        bags.append(list(range(len(g),len(g)+s)))
        g.extend([] for _ in range(s))
    def edge(u,v):
        g[u].append(v)
        g[v].append(u)
    L=len(bags)
    for i,B in enumerate(bags):
        for u in B:
            for v in bags[(i+1)%L]:
                edge(u,v)
    def ecc(s):
        D=[-1]*len(g)
        D[s]=0
        q=deque([s])
        while q:
            u=q.popleft()
            for v in g[u]:
                if D[v]<0:
                    D[v]=D[u]+1
                    q.append(v)
        return max(D)
    n=len(g)
    assert {ecc(u) for u in range(n)}=={L//2}
    def add(B):
        j=len(g)
        g.append([])
        for v in B:
            edge(j,v)
    for i,B in enumerate(bags):
        add(B[::2] if i%2 else B)
    # Include duplicate and cross-bag redundant witnesses. The latter can
    # potentially become centers; evaluate rather than assuming a rise.
    add(bags[0]+bags[1]+bags[2])
    add(bags[0]+bags[1]+bags[2])
    e=list(map(ecc,range(len(g))))
    h=Counter(len(g[u])*len(g[v]) for u,row in enumerate(g) for v in row if u<v)
    lo=sum(c*inv(p)[0] for p,c in h.items())
    hi=sum(c*inv(p)[1] for p,c in h.items())
    lower=sum(local(*(sizes[(i+j)%L] for j in (-2,-1,0,1,2))) for i in range(L))
    assert lo>=lower and min(e)<=L//2+1
    print("BFS example",sizes,"old/new radius",L//2,min(e),
          "new eccentricities",e[n:],"histogram",sorted(h.items()),
          "certified gap bounds",(lo-Q*min(e),hi-Q*min(e)),
          "all-extensions R lower bound",lower)

print("All scaled values have denominator",Q)
for A in (tuple(range(1,7)),tuple(range(1,13)),
          (1,2,3,4,8,16,32,64),(1,4,16,64,256)):
    ring_check(A)
for sizes in ((1,2,1,5,3,1,2,4),(2,1,1,1,16,1,1,1,2,1,1,1)):
    explicit(sizes)
```
