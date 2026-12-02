```python
from itertools import combinations
from math import comb
from functools import cache

@cache
def refined(s):
    # q[l]: stable descents, first letter l+1; u[l]: also no initial descent.
    D = s // 2 + 1
    q = u = [(1,) + (0,) * (D - 1)]
    for j in range(2, s + 1):
        nq, nu = [], []
        for l in range(j):
            a = tuple(sum(p[i] for p in q[l:]) for i in range(D))
            b = tuple(sum(p[i] for p in u[:l]) for i in range(D))
            nu.append(a)
            nq.append(tuple(a[i] + (b[i-1] if i else 0) for i in range(D)))
        q, u = nq, nu
    return q

def weights(r, n, sizes):
    s = r - 1
    return tuple(
        comb(n, s) - comb(n-1-l, s-1-l)
        - sum(k * (comb(m, s) - comb(m-1-l, s-1-l)) for m,k in sizes)
        for l in range(s)
    )

def gamma_from_weights(w):
    return tuple(sum(a*b for a,b in zip(w,col)) for col in zip(*refined(len(w))))

def mask(xs):
    return sum(1 << x for x in xs)

def largest_class(r, n, h):
    classes = [[] for _ in range(n)]
    for S in combinations(range(n), r):
        if S[r-2] >= h:
            classes[sum(S) % n].append(mask(S))
    k = max(range(n), key=lambda k: len(classes[k]))
    return k, classes[k]

def direct(r, n, big):
    # Rebuild all flats. Use the actual top Möbius column in Theorem 4.1,
    # grouped by penultimate flat (hyperplanes have zero gap-one factor).
    s = r - 1
    ordinary = {mask(S) for S in combinations(range(n), s)}
    for H in big:
        elts = [i for i in range(n) if (H >> i) & 1]
        for S in combinations(elts, s):
            ordinary.remove(mask(S))
    hypers = list(ordinary) + big
    top = (1 << n) - 1
    levels = [[mask(S) for S in combinations(range(n), j)] for j in range(s)]
    levels += [hypers, [top]]
    mu = {f: 0 for level in levels for f in level}
    mu[top] = 1
    for level in reversed(levels):
        for f in level:
            g = f
            while g:
                g = (g-1) & f
                if g in mu:
                    mu[g] -= mu[f]
    A = [[1],[1]]
    for j in range(2,s):
        v = A[-1]
        A.append([(k+1)*(v[k] if k < len(v) else 0)
                  + (j-k)*(v[k-1] if k else 0) for k in range(j)])
    H = [(-1)**r * mu[0]] + [0]*s
    for j in range(s):
        a = (-1)**(r-j) * sum(mu[f] for f in levels[j])
        for k,b in enumerate(A[j]):
            for d in range(1, r-j):
                H[k+d] += a*b
    # Alternative description of each coefficient in the interlacing basis:
    # count hyperplanes not containing T, with weight binom(|H|-|T|,s-|T|).
    w = []
    for l in range(s):
        T = (1 << (l+1)) - 1
        w.append(sum(comb(f.bit_count()-l-1, s-l-1) for f in hypers if f&T != T))
    return H,tuple(w)

def expand_gamma(g, s):
    H = [0]*(s+1)
    for i,a in enumerate(g):
        for k in range(s-2*i+1):
            H[i+k] += a*comb(s-2*i,k)
    return H

r,n,h = 9,13,10
res,S = largest_class(r,n,h)
print("literal flats example:",(r,n,h),"residue",res,"C",len(S))
for use_B in (False,True):
    for c in sorted({0,len(S)//2,len(S)}):
        big = ([(1<<h)-1] if use_B else []) + S[:c]
        H, w_flat = direct(r,n,big)
        w = weights(r,n,[(h,int(use_B)),(r,c)])
        g = gamma_from_weights(w)
        assert w == w_flat and min(w) >= 0 and H == expand_gamma(g,r-1)
        print("B",use_B,"c",c,"weights",w,"G",g)

r,n,h = 9,18,12
res,S = largest_class(r,n,h)
assert (res,len(S)) == (12,2543)
for c,target in [(0,(24145,7783545,135483317,313669533,58855953)),
                 (2543,(21602,6527303,105943829,226434461,38674705))]:
    w = weights(r,n,[(h,1),(r,c)])
    g = gamma_from_weights(w)
    assert g == target
    print("sweep example:",(r,n,h,c),"weights",w,"G",g)
print("q basis, rank 9:",refined(8))
```
