```python
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import comb

# Reconstruct the type-D boundary determinant from (2.42)-(2.45) and
# Lemma 2.12. Compare it to the full boundary vector from the actual cells,
# coefficientwise over Z[q,q^-1], including all predicted zero coordinates.

def add(dst, src, shift=0, sign=1):
    for e, v in src.items():
        t = e + shift
        w = dst.get(t, 0) + sign*v
        if w:
            dst[t] = w
        else:
            dst.pop(t, None)

def mul(a, b):
    c = {}
    for e, v in a.items():
        add(c, b, e, v)
    return c

@cache
def signed_perms(k):
    return [(p, (-1)**sum(p[i] > p[j] for i in range(k) for j in range(i+1,k)))
            for p in permutations(range(k))]

def det(A):
    ans = {}
    for p, sign in signed_perms(len(A)):
        v = {0: 1}
        for i, j in enumerate(p):
            v = mul(v, A[i][j])
            if not v:
                break
        add(ans, v, sign=sign)
    return ans

def compositions(k, m):
    if m == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for tail in compositions(k-i, m-1):
                yield (i,)+tail

def direct(v):
    n, k = len(v)-1, sum(v)
    d = 2*n-2
    fixed = {(1,0): v[0], (n,d): v[n]}
    fixed.update({(i+1, 2*i-1): v[i] for i in range(1,n)})
    V = {(0,)*d: {0:1}}
    for s in range(n,0,-1):
        W = defaultdict(dict)
        for h, poly in V.items():
            L = [0]*(d+2)
            def visit(r, weight):
                if r < 0:
                    add(W[tuple(L[1:d+1])], poly, weight)
                    return
                j = 2-2*s+r
                base = max(h[r] if r<d else 0, L[r+1])
                cap = k-base
                choices = (fixed.get((s,r),0),) if j<=0 else range(cap+1)
                for x in choices:
                    if x <= cap:
                        L[r] = base+x
                        visit(r-1, weight+max(0,j)*x)
            visit(d,0)
        V = W
    # Index by the parts of (2.39), here listed in increasing order.
    return {tuple(sum(t>=i for t in h) for i in range(k,0,-1)): p
            for h,p in V.items()}

@cache
def basis(d):
    P = [{0:1}]
    f = [P]
    for a in range(1,d+1):
        g = [{}] + [{e+a-1:-v for e,v in p.items()} for p in P]
        P = [p.copy() for p in P] + [{}]
        for x,y in zip(P,g):
            add(x,y)
        f.append(g)
    return f

def verify(v):
    n, k = len(v)-1, sum(v)
    d, M = 2*n-2, k+n
    S = 2*M-3
    # Each tuple in a row is (coordinate, q exponent, integer coefficient).
    F = [[(i,0,1)] for i in range(v[0])]
    for i in range(1,n+1):
        start = i-1+sum(v[:i])
        for m in range(start,start+v[i]):
            e = (d-2)*(2*m-S)//2
            F.append([(m,0,1),(m+1,1,-1),(S-m,e,1),(S-m+1,e+1,-1)])
    sign = (-1)**sum((i-1)*v[i] for i in range(1,n+1))
    shift = -sum(comb(i-1,2)*v[i] for i in range(1,n+1))
    f = basis(d)
    # Cauchy-Binet computes Min(F) B via a k-by-k determinant.
    @cache
    def column(a,t):
        out = []
        for row in F:
            p = {}
            for r,e,c in row:
                if 0 <= r-t <= a:
                    add(p,f[a][r-t],e,c)
            out.append(p)
        return out
    V = direct(v)
    compared = 0
    for parts in combinations_with_replacement(range(d+1),k):
        A = list(zip(*(column(a,t) for t,a in enumerate(parts))))
        p = {}
        add(p, det(A), shift, sign)
        assert p == V.get(parts,{}), (v,parts,p,V.get(parts,{}))
        compared += 1
    return compared, len(V)

for n in range(2,6):
    vectors = coords = nonzero = 0
    for k in range(4):
        for v in compositions(k,n+1):
            c,b = verify(v)
            coords += c
            nonzero += b
            vectors += 1
    print(f"n={n}: vectors={vectors}, exact Laurent-polynomial identities={coords}, nonzero={nonzero}")
```
