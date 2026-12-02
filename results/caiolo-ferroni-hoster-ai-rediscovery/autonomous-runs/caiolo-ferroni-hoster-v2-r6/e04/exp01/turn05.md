```python
from itertools import combinations, product
from math import comb, prod
from time import monotonic
import sympy as sp

edges = tuple(combinations(range(4), 2))
y = sp.Symbol("y")

def direct_kernel(k, n, defects):
    r = 2*k
    masks = range(16)
    p = [0 if not m else k if m.bit_count() == 1 else r for m in masks]
    for (i,j), d in zip(edges, defects):
        p[(1 << i) | (1 << j)] -= d
    assert all(p[i]+p[j] >= p[i|j]+p[i&j] for i,j in product(masks, repeat=2))
    outside = [tuple(i for i in range(4) if not (m >> i & 1)) for m in masks]

    def rank(a):
        return min(p[m]+sum(a[i] for i in outside[m]) for m in masks)

    # Above k elements a block is already spanned; only its full size can be flat.
    grid = product(*(tuple(range(k))+(ni,) for ni in n))
    flats = []
    for a in grid:
        s = rank(a)
        if all(a[i] == n[i] or rank(a[:i]+(a[i]+1,)+a[i+1:]) > s for i in range(4)):
            flats.append((s,a))
    flats.sort()
    R, A = zip(*flats)
    L = len(A)
    assert (A[0],A[-1],R[-1]) == ((0,)*4,n,r)
    index = {a:i for i,a in enumerate(A)}
    Z = []
    for i,a in enumerate(A):
        options = [tuple((b,comb(ni-ai,b-ai)) for b in (*range(ai,k),ni))
                   for ai,ni in zip(a,n)]
        row = []
        for (u,m),(v,o),(w,pw),(z,q) in product(*options):
            j = index.get((u,v,w,z))
            if j is not None and j != i:
                row.append((j,m*o*pw*q))
        Z.append(row)

    # The orbit-sum matrix of zeta has diagonal 1 and strict part Z.
    # Row-invert zeta to obtain the orbit sums of mu, then form chi^rev
    # directly as mu^rev * zeta. No pair-defect decomposition or C is used.
    bits = 8+r*(sum(n).bit_length()+3)
    X = 1 << bits
    H = [0]*L
    H[-1] = 1
    mu_bottom_top = None
    for a in range(L-2,-1,-1):
        mu = [0]*L
        rev = [0]*L
        mu[a] = 1
        for c in range(a,L):
            m = mu[c]
            if not m:
                continue
            t = m << (bits*(R[c]-R[a]))
            rev[c] += t
            for b,w in Z[c]:
                mu[b] -= m*w
                rev[b] += t*w
        for b,_ in Z[a]:
            reduced,rem = divmod(rev[b],X-1)
            assert rem == 0
            H[a] += (-1)**(R[b]-R[a])*reduced*H[b]
        if a == 0:
            mu_bottom_top = mu[-1]
    h = tuple((H[0] >> (bits*i)) % X for i in range(r))
    assert H[0] >> (bits*r) == 0 and h == h[::-1]
    assert h[0] == (-1)**r*mu_bottom_top
    g = []
    for i in range(k):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return L,h,tuple(g)

def neg_certificate(g):
    P = sp.Poly.from_list(g[::-1], y, domain=sp.QQ)
    sq = P.sqf_part()
    seq = sq.sturm()
    def V(values):
        signs = [z > 0 for z in values if z != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (sq.degree(), V([f.LC()*(-1)**f.degree() for f in seq]),
            V([f.eval(0) for f in seq]), V([f.LC() for f in seq]))

known = {
    5:(1360876182,719120331955,19593015265179,81120332916828,48021675762022),
    6:(230946684336,494979627194663,36224210173689890,422005371920166742,
       1036206514419409711,423381735955937236),
    7:(38263676318032,329903777498241262,59529871966441288200,1611783118091853501986,
       10400515006391297279111,16930528509644879017519,5066653493340820204661)
}
start = monotonic()
for k in (5,6,7):
    n = (k,8*k,2*k,k)
    u = k//2+1
    v = k-u
    table = {}
    for i,j in product(range(2),repeat=2):
        ds = (u-i,v-j,v,v,v,u)
        nf,h,g = direct_kernel(k,n,ds)
        cert = neg_certificate(g)
        print("k",k,"n",n,"defects",ds,"types",nf,"mu",h[0],
              "Sturm (squarefree degree,V-,V0,V+)",cert,flush=True)
        if cert != (k-1,k-1,0,0):
            print("review H, G",h,g,flush=True)
        table[i,j] = g
    assert table[0,0] == known[k]
    mixed = tuple(a-b-c+d for a,b,c,d in zip(table[0,0],table[1,0],table[0,1],table[1,1]))
    print("mixed difference lowering incident edges 01 and 02",mixed,"seconds",
          round(monotonic()-start,2),flush=True)

# This boundary merges each opposite pair into a single rank-k block.
k = 5
n = (5,5,5,5)
ds = (k,0,0,0,0,k)
nf,h,g = direct_kernel(k,n,ds)
print("merged pairs",k,n,ds,"types",nf,"G ascending",g,"Sturm",neg_certificate(g),flush=True)
assert g[0] == comb(2*k-1,k-1)**2
```
