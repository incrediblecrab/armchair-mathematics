```python
from functools import cache
from sympy import ZZ
from sympy.polys.rings import ring

R, q, Q = ring("q,Q", ZZ)
zero, one = R.zero, R.one

@cache
def gb(n, k, large):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    t = Q if large else q
    return gb(n-1, k-1, large) + t**k * gb(n-1, k, large)

def rank(T):
    return T[0] + T[2]

def lower(T, U):
    d, k, j = T
    e, h, i = U
    if e > d or h > k or i > j:
        return zero
    exact = sum(((-1)**a * q**(a*(a-1)//2) * gb(k-h, a, False)
                 * gb(d-h-a, e-h-a, True) for a in range(k-h+1)), zero)
    return gb(j, i, False) * q**(i*(k-h)) * gb(k, h, False) * exact

top = (3, 3, 2)
types = sorted(((d,k,j) for d in range(4) for k in range(d+1)
                for j in range(3) if lower(top, (d,k,j))), key=rank)
r = list(map(rank, types))
N = [[lower(T,U) for U in types] for T in types]
n = len(types)
assert types[0] == (0,0,0) and types[-1] == top
assert all(N[t][t] == one and all(not v for v in N[t][t+1:]) for t in range(n))

# M[t][u] sums mu(U,T) over all flats U of type u below a fixed T.
M, H = [], []
for t in range(n):
    row = [-sum((N[t][w]*M[w][u] for w in range(u,t) if N[t][w]), zero)
           for u in range(t)] + [one]
    M.append(row)
    if t == 0:
        H.append([one])
        continue
    ht = [zero]*r[t]
    for u in range(t):
        g = r[t]-r[u]
        if not N[t][u]:
            continue
        mj = [zero]*(g+1)
        for w in range(u,t+1):
            if N[t][w] and M[w][u]:
                mj[r[w]-r[u]] += N[t][w]*M[w][u]
        assert sum(mj,zero) == zero
        partial = zero
        for ell in range(g):
            partial += mj[ell]
            kernel_coeff = (-1)**(g+1)*partial
            for b, hb in enumerate(H[u]):
                ht[ell+b] += kernel_coeff*hb
    H.append(ht)

h0,h1,h2,h3,h4 = H[-1]
assert (h0,h1) == (h4,h3)
A = h0
B = h1-4*A
C = h2-6*A-2*B
D = B**2-4*A*C

# Independent flag-count calculation of the same three coefficients.
@cache
def flag(t, mask):
    if not mask:
        return one
    k = mask.bit_length()
    return sum((N[t][u]*flag(u,mask ^ (1<<(k-1)))
                for u in range(t) if r[u] == k and N[t][u]), zero)

def beta(mask):
    return sum(((-1)**((mask^s).bit_count())*flag(n-1,s)
                for s in range(16) if (s & mask) == s), zero)

assert (A,B,C) == (beta(15),beta(14)+beta(13)+beta(11),beta(10))

def sub(f, a, b):
    return sum((c*a**i*b**j for (i,j),c in f.items()), zero)

def stats(f):
    v = list(f.values())
    return (len(v), sum(c<0 for c in v), min(v) if v else None, f.get((0,0),0))

print("types:", n, "strict comparable type pairs:", sum(bool(N[t][u]) for t in range(n) for u in range(t)))
for q0,m in [(2,1),(2,2),(2,3),(3,2),(3,3)]:
    print("q,m,A,B,C,D:", q0,m,*(sub(f,q0,q0**m) for f in (A,B,C,D)))

print("Shift certificates: (nonzero coefficients, negative coefficients, minimum nonzero coefficient, constant)")
a = q+2
for label,b in [("m=1",a),("m=2",a**2),("Q>=q^2",a**2+Q),("Q>=q^3",a**3+Q)]:
    print(label, {name:stats(sub(f,a,b)) for name,f in
                  [("A",A),("B",B),("C",C),("B-A-C",B-A-C),("D",D)]})

for name,f in [("A",A),("B",B),("C",C)]:
    print(name, "by power of Q: (Q degree, highest q degree, coefficient there)",
          [(j,i,f[i,j]) for j in sorted({j for i,j in f})
           for i in [max(i for i,k in f if k == j)]])
    print(name, "leading (q degree, coefficient) at m=1,2,3,4:",
          [max((i,c) for (i,j),c in sub(f,q,q**m).items()) for m in (1,2,3,4)])

print("m=2 contributions to f24: (coatom type, q degree, leading coefficient)")
for t,T in enumerate(types):
    if r[t] == 4:
        f = sub(N[-1][t]*flag(t,2),q,q**2)
        if f:
            print(T, *max((i,c) for (i,j),c in f.items()))
```
