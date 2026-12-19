```python
from collections import Counter
from functools import cache
from math import factorial, prod
import numpy as np

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

@cache
def remove_rim_hook(shape, k):
    h = len(shape)
    beta = tuple(v+h-1-i for i,v in enumerate(shape))
    out = []
    for i,b in enumerate(beta):
        t = b-k
        if t < 0 or t in beta:
            continue
        moved = sorted(beta[:i]+(t,)+beta[i+1:], reverse=True)
        nu = tuple(v for j,x in enumerate(moved) if (v := x-h+1+j))
        out.append(((-1)**sum(t<x<b for x in beta), nu))
    return out

@cache
def char(shape, rho):
    if not rho:
        return int(not shape)
    return sum(s*char(nu,rho[1:]) for s,nu in remove_rim_hook(shape,rho[0]))

def factors(f, ex):
    g = list(f)
    for e,v in ex.items():
        for _ in range(max(v,0)):
            for d in range(len(g)-1,e-1,-1):
                g[d] -= g[d-e]
        for _ in range(max(-v,0)):
            for d in range(e,len(g)):
                g[d] += g[d-e]
    return g

def check(mu, lam, valuation, offset, omitted, residual_degree, half):
    n = sum(mu)
    cells = [(w-j, sum(y>=j for y in mu[i+1:]))
             for i,w in enumerate(mu) for j in range(1,w+1)]
    D = sum(a+2*l+1 for a,l in cells)
    classes = list(partitions(n,n))
    lower = [s for s in classes if s != mu and
             all(sum(s[:j])<=sum(mu[:j]) for j in range(1,len(mu)+1))]
    target = lower.index(lam)
    X = np.array([[char(s,r) for r in classes] for s in lower], dtype=object)
    hist = [np.array([char(mu,r) for r in classes], dtype=object)]
    order = factorial(n)
    sizes = np.array([order//prod(k**v*factorial(v) for k,v in Counter(r).items())
                      for r in classes], dtype=object)
    assert sum(sizes)==order and not (X @ (sizes*hist[0])).any()
    char.cache_clear()
    remove_rim_hook.cache_clear()

    # W[d,rho] = [q^d] product_i 1/(1+q^rho_i), the weight in (2.1).
    W = []
    for rho in classes:
        w = [1]+[0]*D
        for e in rho:
            for d in range(e,D+1):
                w[d] -= w[d-e]
        W.append(w)
    W = np.array(W,dtype=object).T.copy()
    # At q=0 the Schur Gram matrix is I. Impose <s_beta,P_mu>=0
    # for every beta strictly below mu, one exact series coefficient at a time.
    raw = [0]
    for d in range(1,D+1):
        known = sum((W[j]*hist[d-j] for j in range(1,d+1)),
                    np.zeros(len(classes),dtype=object))
        rhs = -(X @ (sizes*known))
        assert not (rhs % order).any()
        u = rhs // order
        raw.append(int(u[target]))
        hist.append(X.T @ u)
    cell = Counter(a+2*l+2 for a,l in cells)
    cell[1] -= n
    direct = factors(raw,cell)

    # Rebuild the independently obtained factored seed polynomial.
    rem = [0]*(D+1)
    for i in range(residual_degree+1):
        rem[valuation+i] = half[min(i,residual_degree-i)]
    keep = Counter(a+2*l+offset for a,l in cells)
    assert keep >= Counter(omitted)
    keep.subtract(omitted)
    keep[1] -= sum(keep.values())
    assert factors(rem,keep) == direct
    nz = [i for i,v in enumerate(direct) if v]
    print("raw (2.1)+(1.1) agreement",mu,lam,"class columns",len(classes),
          "orthogonality constraints",len(lower),"degrees",(0,D),
          "support",(nz[0],nz[-1]),"middle",direct[D//2],
          "negative",sum(v<0 for v in direct),flush=True)

check((7,6,3,2),(4,4,3,3,3,1),5,1,(4,4,9,12),33,
      [1,9,39,113,255,487,823,1263,1793,2391,3031,3682,4311,4886,5370,5721,5905])
check((7,6,5,2),(5,5,4,4,2),4,2,(4,7,8,11,14),31,
      [2,9,23,46,81,130,191,261,338,419,498,570,634,687,723,740])
check((8,6,4,3),(5,4,3,3,3,3),6,2,(4,7,7,10,11,15),36,
      [1,6,19,45,91,164,268,406,581,791,1029,1288,1558,1822,2064,2272,2432,2531,2564])
```
