```python
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial
import numpy as np

def prefix(A):
    for axis in range(A.ndim):
        A = A.cumsum(axis=axis)
    return A

def lower_response(lam, mu, t):
    # Return C[p,q]: number of fillings whose first-row last two entries
    # are respectively >= p and >= q. Cut the first two row paths just
    # before their east steps leaving x = lam[0]-2.
    k, m = len(lam), len(mu)
    L = lam[0]
    assert k >= 2 and lam[1] == L-1 and max(mu, default=0) <= L-2
    odd = (k-m) % 2
    H = t+1
    sinks = [(L-2,h) for h in range(1,H+1)]
    sinks += [(lam[i],t+i) for i in range(2,k)]
    n = len(sinks)
    def paths(x,y):
        return [comb(X-x+Y-y,X-x) if X>=x and Y>=y else 0 for X,Y in sinks]

    F = np.array([paths(x,i+1) for i,x in enumerate(mu)],object).reshape(m,n)
    if k > m:
        B = np.array([paths(1,y) for y in range(m+1,t+k)],object)
        sums = B.cumsum(axis=0)
        K = (sums-B).T @ B
        K = K-K.T
        single = sums[-1]
    else:
        K = np.zeros((n,n),object)
        single = np.zeros(n,object)

    # Move the two variable sinks to the front of the path Pfaffian.
    # All height-pair counts then use the same fixed Pfaffian minors.
    s = m+k-2+odd
    T = np.zeros((s,s),object)
    sl = slice(m,m+k-2)
    T[:m,sl], T[sl,:m], T[sl,sl] = F[:,H:], -F[:,H:].T, K[H:,H:]
    U = np.zeros((H,s),object)
    U[:,:m], U[:,sl] = -F[:,:H].T, K[:H,H:]
    if odd:
        U[:,-1] = single[:H]
        T[sl,-1], T[-1,sl] = single[H:], -single[H:]

    @lru_cache(None)
    def pf(S):
        if not S:
            return 1
        return sum((-1)**(j-1)*T[S[0],S[j]]*pf(S[1:j]+S[j+1:])
                   for j in range(1,len(S)) if T[S[0],S[j]])
    ix = tuple(range(s))
    M = np.zeros_like(T)
    for i in ix:
        for j in range(i+1,s):
            M[i,j] = (-1)**(i+j)*pf(tuple(v for v in ix if v!=i and v!=j))
            M[j,i] = -M[i,j]
    A = (-1)**(m*(m-1)//2)*(pf(ix)*K[:H,:H] + U @ M @ U.T)
    pf.cache_clear()

    # With top-row last entries p,q, the cut heights are 1+p and h,
    # where 1+q < h <= t+1. The two paths past the cut are then unique.
    exact = np.triu(A[:t,::-1].cumsum(axis=1)[:,::-1][:,1:])
    assert np.all(exact >= 0)
    return prefix(exact[::-1,::-1])[::-1,::-1]

def upper_dual_response(b,v,t):
    # Rotate the upper rectangle and complement its labels. Its seam is
    # now the same lower-bound query on the top-right two cells.
    if v == 2:
        g = np.triu(np.ones((t,t),object))
        for _ in range(1,b):
            g = np.triu(prefix(g))
        return prefix(g)[::-1,::-1].T
    return lower_response(tuple(range(b+v,v,-1)),tuple(range(b,0,-1)),t)

def two_columns(C,a):
    # Contract C with the first two columns, retaining the whole second
    # column. z is the bottom entry of column one; the bottom entry of
    # column two indexes the second axis of C.
    t = len(C)
    x = np.arange(t).reshape(-1,1)
    g = np.triu(C)
    M = g.cumsum(axis=0)
    Q = (g*(x+1)).cumsum(axis=0)
    if a == 2:
        return np.triu(Q + (x+1)*(M[-1]-M))
    assert a == 3
    P = (g*((x+1)*(x+2)//2)).cumsum(axis=0)
    H = np.zeros((t,t,t),object)
    for i in range(t):
        for j in range(i,t):
            z = i*(i+1)//2
            H[i,j,j:] = (P[i,j:] + (i+1)*(Q[j,j:]-Q[i,j:])
                         - z*(M[j,j:]-M[i,j:])
                         + ((i+1)*(j+1)-z)*(M[-1,j:]-M[j,j:]))
    return H

def glued(t,lower,b,v,a,w):
    if t == 0:
        return 0
    assert a in (2,3) and w >= 4
    left = two_columns(lower_response(*lower,t),a)
    right = two_columns(upper_dual_response(b,v,t),a)
    right = right.transpose()[(slice(None,None,-1),)*a]
    ix = np.ogrid[tuple(slice(0,t) for _ in range(a))]
    ordered = np.logical_and.reduce(np.broadcast_arrays(
        *[ix[i] <= ix[i+1] for i in range(a-1)]))
    for _ in range(w-4):
        left = prefix(left)*ordered
    return int(np.sum(prefix(left)*right))

def analyze(name,lower,b,v,a,w,control=None):
    d = sum(lower[0])-sum(lower[1])+b*v+a*w
    vals = [glued(t,lower,b,v,a,w) for t in range(d+2)]
    assert vals[:2] == [0,1]
    D = factorial(d)
    scaled = [0]*(d+1)
    falling, delta = [1], vals
    for k in range(d+1):
        n = delta[0]*(D//factorial(k))
        for j,vv in enumerate(falling):
            scaled[j] += n*vv
        delta = [y-x for x,y in zip(delta,delta[1:])]
        falling = [x-k*y for x,y in zip([0]+falling,falling+[0])]
    lin = Fraction(scaled[1],D)
    assert delta == [0] and scaled[0]==0
    if control:
        assert (vals[2:5],lin)==control,(name,vals[2:5],lin)
    print(name,"d",d,"F(2..4)",vals[2:5],"F'(0)",lin,
          "nonpositive degrees",[i for i in range(1,d+1) if scaled[i]<=0],flush=True)

core = ((13,12,11,9,8,7,6,5,4,3,2),(7,3,2))
stair = lambda c: (tuple(range(c,0,-1)),())
analyze("seed via both seams",stair(5),2,4,3,5,
        ([10208,14832286,6215408112],Fraction(147571,8562829275)))
analyze("strip (4,3) via both seams",core,3,2,2,6,
        ([887891,76387829165,1408023620840385],Fraction(56963219153,554093421106024800)))
analyze("strip (16,2)",core,2,2,2,18)
analyze("strip (2,16)",core,16,2,2,4)
analyze("blocks (7,3,7,4,7)",stair(7),4,7,3,7)
```
