```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp

q = 2
# F4 elements 0,1,a,1+a encoded as 0,1,2,3; 4 denotes infinity.
inf, zero, plane = 4, -1, 5
left = (0, 1, inf)
twists = {
    "z": left,
    "z+a": tuple(z if z == inf else z ^ 2 for z in left),
    "a*z": tuple(z if z == inf else 2*z for z in left),
}

def dim(L):
    return 0 if L == zero else 2 if L == plane else 1

def sub(L, M):
    return L == zero or M == plane or L == M

def meetdim(L, R):
    if sub(L, R):
        return dim(L)
    if sub(R, L):
        return dim(R)
    return 0

def rank(a):
    p, t, L, R = a
    return p + t + dim(L) + dim(R) - meetdim(L, R)

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

@cache
def ext(m, p, L, u, M):
    if u < p or not sub(L, M):
        return 0
    return q**((2-dim(M))*(u-p)) * gaussian(m-p, u-p)

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_certificate(coeff):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(coeff[::-1], x, domain=sp.QQ)
    chain = f.sturm()
    minus = [sp.sign(g.LC()) * (-1)**g.degree() for g in chain]
    at0 = [sp.sign(g.eval(0)) for g in chain]
    return (variations(minus), variations(at0), f.gcd(f.diff()).degree())

for name, right in twists.items():
    c = len(set(left) & set(right))
    print("twist", name, "left/right directions", left, right, "shared", c)
    LT, RT = (zero, *left, plane), (zero, *right, plane)
    states = []
    for a in product(range(4), range(5), LT, RT):
        p, t, L, R = a
        covers = [(p,t,M,R) for M in LT if sub(L,M) and dim(M)==dim(L)+1]
        covers += [(p,t,L,M) for M in RT if sub(R,M) and dim(M)==dim(R)+1]
        if p < 3:
            covers.append((p+1,t,L,R))
        if t < 4:
            covers.append((p,t+1,L,R))
        if all(rank(b) > rank(a) for b in covers):
            states.append(a)
    states.sort(key=rank, reverse=True)
    bottom = (0,0,zero,zero)
    counts = [0]*10
    P = {}
    for a in states:
        p,t,L,R = a
        ra = rank(a)
        counts[ra] += ext(3,0,zero,p,L) * ext(4,0,zero,t,R)
        d = 9-ra
        v = [0]*d + [(-1)**d]
        for (u,w,M,N), poly in P.items():
            n = ext(3,p,L,u,M) * ext(4,t,R,w,N)
            if not n:
                continue
            h = rank((u,w,M,N))-ra
            assert h > 0
            factor = -((-1)**h)*n
            for j, val in enumerate(poly):
                for k in range(h+1):
                    v[j+k] += factor*val
        if d:
            assert v.pop() == 0 and v == v[::-1]
        P[a] = v
    assert counts[1] == 31+63-c and counts[0] == counts[9] == 1
    H = P[bottom]
    G = []
    for i in range(5):
        G.append(H[i] - sum(g*comb(8-2*j,i-j) for j,g in enumerate(G)))
    print("flat counts by rank:", counts)
    print("H*, ascending:", H)
    print("gamma, ascending:", G)
    print("H* Sturm (V(-inf), V(0), gcd degree):", sturm_certificate(H))
    print("gamma Sturm:", sturm_certificate(G))
```
