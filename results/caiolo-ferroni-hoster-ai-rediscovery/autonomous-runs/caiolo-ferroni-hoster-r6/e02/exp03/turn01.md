```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb
import sympy as sp

t = sp.Symbol("t")

@cache
def gaussian(q, n, k):
    if k == 0 or k == n:
        return 1
    return gaussian(q, n-1, k-1) + q**k * gaussian(q, n-1, k)

def plane(q, mask):
    D = [(1,v,w) for v in range(1,q) for w in range(1,q)
         if not (mask & 1 and v == 1)
         and not (mask & 2 and v == w)
         and not (mask & 4 and (1+v+w) % q == 0)]
    normals = ([(1,b,c) for b in range(q) for c in range(q)]
               + [(0,1,c) for c in range(q)] + [(0,0,1)])
    hist = Counter(sum((a+b*v+c*w) % q == 0 for _,v,w in D)
                   for a,b,c in normals)
    N = len(D)
    assert max(hist) < N
    assert sum(i*m for i,m in hist.items()) == (q+1)*N
    assert sum(comb(i,2)*m for i,m in hist.items()) == comb(N,2)

    # Independently construct each secant from pairs, without enumerating normals.
    secants = defaultdict(set)
    for p,s in combinations(D,2):
        _,v,w = p
        _,b,c = s
        h = ((v*c-w*b) % q, (w-c) % q, (b-v) % q)
        scale = pow(next(a for a in h if a), -1, q)
        secants[tuple(a*scale % q for a in h)].update((p,s))
    counts = {i:m for i,m in hist.items() if i >= 2}
    assert Counter(map(len,secants.values())) == counts
    return N, counts, (1, N, len(secants), sum(map(len,secants.values())))

def gamma(h):
    n = len(h)-1
    residual = list(h)
    g = []
    for i in range(n//2+1):
        a = residual[i]
        g.append(a)
        for k in range(n-2*i+1):
            residual[i+k] -= a*comb(n-2*i,k)
    assert not any(residual)
    return tuple(g)

def kernel_grid(q, N, counts):
    # Projected types: 1 = point, i >= 2 = i-point line, 0 = full plane.
    types = {1:(1,{1:1})}
    for i in sorted(counts):
        types[i] = (2,{1:i,i:1})
    types[0] = (3,{**counts,1:N,0:1})
    F, result = {}, {}
    for j in range(11):
        for u,(s,below) in types.items():
            r = j+s
            lower = [(r,1,(1,))]  # rank gap, multiplicity, bottom row of K^-1
            for v,b in below.items():
                a = types[v][0]
                for k in range(j+1):
                    e = r-k-a
                    if e:
                        lower.append((e, b*gaussian(q,j,k)*q**((j-k)*a), F[v,k]))
            f, h = [0]*(r+1), [0]*(r+1)
            for e,m,A in lower:
                m *= (-1)**e
                for i,c in enumerate(A):
                    z = m*c
                    h[i+e] += z
                    for k in range(i,i+e+1):
                        f[k] -= z
            F[u,j] = tuple(f)
            h = [a+b for a,b in zip(h,f)]  # include the diagonal term of V
            assert h[-1] == 0 and h[:-1] == h[:-1][::-1]
            if u == 0 and j >= 6:
                result[j] = (gamma(h[:-1]), tuple(h[:-1]))
    return result

# Independent flag computation. In a projected chain, repeats of a dimension
# repeat the same subspace. The four possible choices have multiplicities
# 1, number of points, number of secants, number of point-secant incidences.
@cache
def flag_weights(q, mask, s, j):
    if not mask:
        return (1,0,0,0)
    rank = mask.bit_length()
    rest = mask ^ (1 << (rank-1))
    out = [0]*4
    for a in range(1,s+1):
        k = rank-a
        if 0 <= k <= j:
            mult = gaussian(q,j,k)*q**((j-k)*a)
            bit = {1:1,2:2,3:0}[a]
            for i,c in enumerate(flag_weights(q,rest,a,k)):
                out[i | bit] += mult*c
    return tuple(out)

@cache
def flag_gamma_weights(q,d):
    n = d+2
    beta = [list(flag_weights(q,m,3,d)) for m in range(1<<n)]
    for i in range(n):
        bit = 1<<i
        for m in range(1<<n):
            if m & bit:
                for k in range(4):
                    beta[m][k] -= beta[m^bit][k]
    out = [[0]*4 for _ in range(n//2+1)]
    for S in range(1<<(n-1)):
        if not (S & (S<<1)):
            for k,c in enumerate(beta[((1<<n)-1)^S]):
                out[S.bit_count()][k] += c
    return out

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ).sqf_part().to_field()
    seq = [p,p.diff()]
    while not seq[-1].is_zero:
        rem = -seq[-2].rem(seq[-1])
        if rem.is_zero:
            break
        content, primitive = rem.primitive()
        seq.append(primitive if content > 0 else -primitive)
    lead = [int(sp.sign(f.LC())) for f in seq]
    vm = variations([s*(-1)**f.degree() for s,f in zip(lead,seq)])
    vz = variations([int(sp.sign(f.eval(0))) for f in seq])
    vp = variations(lead)
    return (p.degree(), vm, vz, vp)

print("Mask bits 1,2,4 = u-v,v-w,u+v+w. Gamma coefficients in ascending order.")
print("Sturm tuple = (square-free degree, variations at -infinity, 0, +infinity).")
summary = Counter()
for q in (5,7):
    seen = {}
    for mask in range(8):
        N, counts, stats = plane(q,mask)
        rows = kernel_grid(q,N,counts)
        print("PLANE",q,mask,"(1,N,L,I) =",stats,"secant histogram =",counts)
        for d,(g,h) in rows.items():
            other = tuple(sum(a*b for a,b in zip(row,stats))
                          for row in flag_gamma_weights(q,d))
            assert other == g, (q,mask,d,g,other)
            cert = sturm(g)
            deg,vm,vz,vp = cert
            summary[d,len(g)-1,deg,vm-vz,vz-vp] += 1
            key = (d,g)
            record = ("same Gamma as mask",seen[key]) if key in seen else g
            seen.setdefault(key,mask)
            print("ROW",q,mask,d,"Gamma =",record,"Sturm =",cert)
            if vm-vz != deg or g[0] <= 0:
                print("INSPECT",q,mask,d,"H* =",h,"direct H* Sturm =",sturm(h))
    flag_weights.cache_clear()
print("SUMMARY (d,Gamma degree,square-free degree,negative roots,positive roots): multiplicity")
print(sorted(summary.items()))
```
