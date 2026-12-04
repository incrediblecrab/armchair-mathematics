```python
from functools import cache, lru_cache
from math import factorial, isqrt
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix

# Independently audit the exhaustive tableau search: compute all base coefficients
# through outer size 26 in six variables by the horizontal-strip Pieri identity.
N, rank = 26, 6
start = monotonic()

def parts(s, cap, rows):
    if s == 0:
        yield ()
    elif rows:
        for x in range(min(s, cap), 0, -1):
            for tail in parts(s-x, x, rows-1):
                yield (x,) + tail

P = [list(parts(s, s, rank)) for s in range(N+1)]
idx = [{v:i for i,v in enumerate(ps)} for ps in P]
which = [{n:np.array([i for i,v in enumerate(ps) if len(v)==n], dtype=int)
          for n in (5,6)} for ps in P]

@cache
def strips(v, t):
    # Interlacing: the increase in row i>0 is at most v[i-1]-v[i].
    u = list(v) + [0]*(rank-len(v))
    out = []
    def visit(i, left):
        if i == 0:
            u[0] += left
            out.append(tuple(x for x in u if x))
            u[0] -= left
            return
        old = u[i]
        for x in range(min(left, u[i-1]-old)+1):
            u[i] = old+x
            visit(i-1, left-x)
        u[i] = old
    visit(min(len(v),rank-1), t)
    return tuple(out)

@lru_cache(maxsize=160)
def pieri(s, t):
    rr, cc = [], []
    dest = idx[s+t]
    for j, v in enumerate(P[s]):
        for w in strips(v,t):
            rr.append(dest[w])
            cc.append(j)
    return csr_matrix((np.ones(len(rr),np.int32), (rr,cc)),
                      shape=(len(dest),len(P[s])))

# In each homogeneous product the smaller factor has <=13 boxes.
# Every LR coefficient with that factor rho is <= f^rho <= sqrt(|rho|!).
# The intermediate Pieri sum has at most p_6(|rho|) such nonnegative terms.
assert max(len(P[k])*isqrt(factorial(k)) for k in range(N//2+1)) < 2**31
stats = np.zeros((N+1, 2, 2),dtype=np.int64)
first = {}
for a in range(N+1):
    for lo in range(0,len(P[a]),24):
        hi = min(lo+24,len(P[a]))
        products = {}
        for b in range(min(a,N-a)+1):
            for mu in P[b]:  # Descending lexicographic order within degree.
                if len(mu)<=1:
                    mat = pieri(a,b)[:,lo:hi].toarray()
                else:
                    alpha, t = mu[:-1], mu[-1]
                    mat = pieri(a+b-t,t) @ products[alpha]
                    # s_alpha h_t = s_mu + sum_{rho lexicographically > mu} s_rho.
                    for rho in strips(alpha,t):
                        if rho != mu:
                            assert rho > mu
                            mat -= products[rho]
                assert mat.min() >= 0
                products[mu] = mat
                for d,n in enumerate((5,6)):
                    ix = which[a+b][n]
                    sub = mat[ix]
                    f = 1 if a==b else 2  # Ordered (lambda,mu) pairs.
                    stats[a+b,d,0] += f*np.count_nonzero(sub)
                    stats[a+b,d,1] += f*np.count_nonzero(sub==3)
                    if len(ix) and (n not in first or a+b<first[n][0]):
                        hits = np.argwhere(sub==3)
                        if len(hits):
                            r,c = map(int,hits[0])
                            first[n] = (a+b,P[a][lo+c],mu,P[a+b][ix[r]])
    if monotonic()-start > 240:
        print("Time stop; outer sizes through",a,"are complete",flush=True)
        break

last = a
print("Independent Pieri audit: size, rank-5 (positive,three), rank-6 (positive,three)")
for s in range(5,last+1):
    print(s,stats[s].tolist())
print("TOTAL",stats[:last+1].sum(axis=0).tolist(),"first examples",first,
      "seconds",round(monotonic()-start,1),flush=True)

# For the first-search examples, check the simple two-coordinate certificate
# separately. The forced rows use x=#1 in row 2 and y=#2 in row 3.
from itertools import product
for n in (5,6):
    lam = (2,1,1)+(0,)*(n-3)
    nu = (4,3,2)+(1,)*(n-3)
    mu = (3,2)+(1,)*(n-3)+(0,)
    def rows(M,x,y):
        return [(2*M,), (x,2*M-x), (0,y,M-y), (M-x,x-y,y,0)] + [
            tuple(M if j==r-1 else 0 for j in range(r+1)) for r in range(4,n)]
    def slacks(M,x,y):
        R = rows(M,x,y)
        prev = [0]*n
        out = []
        for r,v in enumerate(R):
            assert sum(v)==M*(nu[r]-lam[r])
            out.extend(v)
            if r:
                out.extend(M*(lam[r-1]-lam[r])+sum(R[r-1][:j])-sum(v[:j+1])
                           for j in range(r+1))
                out.extend(prev[j-1]-prev[j]-v[j] for j in range(1,r+1))
            for j,w in enumerate(v):
                prev[j] += w
        assert prev==[M*m for m in mu]
        return out
    # Every slack is homogeneous linear in (M,x,y), so evaluation on the
    # three generating rays certifies nonnegativity on the entire cone.
    S = list(zip(*(slacks(1,x,y) for x,y in [(1,1),(1,0),(0,0)])))
    assert all(min(s)>=0 for s in S)
    assert {(1,0,0),(0,1,0),(0,0,1)} <= set(S)
    print("Example",n,(lam,mu,nu),"distinct LR slacks expressed in (y,x-y,M-x):",
          sorted(set(S)))
```
