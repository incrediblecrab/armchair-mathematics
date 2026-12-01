```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
from functools import cache

V = range(4)
P = list(product(range(4), repeat=4))  # 3 denotes a whole class
def rank(c):
    return min(sum(c[i] for i in V if not (s >> i & 1))
               + 6 - comb(4 - s.bit_count(), 2) for s in range(16))

R = {a: rank(a) for a in P}
flats = sorted((a for a in P if all(
    a[i] == 3 or R[a[:i] + (a[i]+1,) + a[i+1:]] > R[a] for i in V
)), key=lambda a: (R[a], a))
lower = {a: [b for b in flats if R[b] < R[a] and all(x <= y for x,y in zip(b,a))]
         for a in flats}
top = (3,)*4
print("flat profiles by rank:", [sum(R[a] == r for a in flats) for r in range(7)])

def compute(m, check_flags):
    F, flags = {}, {}
    for a in flats:
        r = R[a]
        f = [int(r == 0)] + [0]*r
        if check_flags:
            chains = {0: 1}
        for b in lower[a]:
            n = prod(comb(m[i] if a[i] == 3 else a[i], b[i])
                     for i in V if b[i] != 3)
            d = r - R[b]
            w = n if d % 2 else -n
            for j, v in enumerate(F[b]):
                wv = w*v
                for k in range(j, j+d+1):
                    f[k] += wv
            if check_flags and R[b]:
                bit = 1 << (R[b]-1)
                for s, v in flags[b].items():
                    chains[s|bit] = chains.get(s|bit, 0) + n*v
        F[a] = f
        if check_flags:
            flags[a] = chains
    h = F[top][:]
    for b in lower[top]:
        d = 6 - R[b]
        w = (-1)**d * prod(comb(m[i], b[i]) for i in V if b[i] != 3)
        for j, v in enumerate(F[b]):
            h[d+j] += w*v
    assert h.pop() == 0 and h == h[::-1]
    g0 = h[0]
    g1 = h[1]-5*g0
    g = (g0, g1, h[2]-10*g0-3*g1)
    if check_flags:
        beta = [flags[top].get(s, 0) for s in range(32)]
        for i in range(5):
            for s in range(32):
                if s >> i & 1:
                    beta[s] -= beta[s ^ (1 << i)]
        assert g == tuple(sum(beta[31^s] for s in range(16)
                              if not (s & (s << 1)) and s.bit_count() == j)
                          for j in range(3))
    return g

def D(g):
    a,b,c = g
    return b*b-4*a*c

nodes = (3,4,6)
grid = {m: compute(m, all(v in nodes for v in m))
        for m in combinations_with_replacement((3,4,6,12,48,192),4)}
print("grid size, failures:", len(grid), [m for m,g in grid.items() if D(g)<0])
for m in [(3,)*4, (3,3,3,192), (192,)*4]:
    print("sample m, gamma, D:", m, grid[m], D(grid[m]))
print("grid D extrema:", min((D(g),m) for m,g in grid.items()),
      max((D(g),m) for m,g in grid.items()))
print("smallest relative D:", min((Fraction(D(g),g[1]**2),m) for m,g in grid.items()))

def lines(shape, axis):
    for base in product(*(range(n) if i != axis else (0,) for i,n in enumerate(shape))):
        yield [base[:axis]+(j,)+base[axis+1:] for j in range(shape[axis])]

# Tensor interpolation in B_e = product_i binom(m_i-3, e_i).
E = list(product(range(3), repeat=4))
C = []
for j in range(3):
    A = {e: grid[tuple(sorted(nodes[k] for k in e))][j] for e in E}
    for axis in V:
        for keys in lines((3,)*4, axis):
            a,b,c = (A[k] for k in keys)
            u,rem = divmod(c-3*b+2*a,3)
            assert rem == 0
            A[keys[0]], A[keys[1]], A[keys[2]] = a, b-a, u
    C.append(A)
coeff = {e: tuple(A[e] for A in C) for e in E}
assert all(coeff[e] == coeff[tuple(sorted(e))] for e in E)
print("gamma coefficient rows (sorted exponent, g0,g1,g2):")
for e in combinations_with_replacement(range(3),4):
    print(e, *coeff[e])

@cache
def interp(m):
    B = [[1, v-3, comb(v-3,2)] for v in m]
    ans = [0]*3
    for (a,b,c,d), row in coeff.items():
        w = B[0][a]*B[1][b]*B[2][c]*B[3][d]
        for j in range(3):
            ans[j] += w*row[j]
    return tuple(ans)

assert all(interp(m) == g for m,g in grid.items())
active = [g for g in coeff.values() if any(g)]
print("common cuts: q, min over active rows of -q^2 G_row(-1/q):",
      [(q,min(q*b-q*q*a-c for a,b,c in active)) for q in range(1,21)
       if min(q*b-q*q*a-c for a,b,c in active) >= 0])

def differences(shape, point):
    A = {e: D(interp(tuple(sorted(point(e)))))
         for e in product(*(range(n) for n in shape))}
    for axis in V:
        for keys in lines(shape, axis):
            col = [A[k] for k in keys]
            for k in keys:
                A[k] = col[0]
                col = [y-x for x,y in zip(col,col[1:])]
    return A

for name, shape, point in [
    ("independent offsets", (5,5,5,5), lambda e: tuple(3+x for x in e)),
    ("sorted gaps", (17,13,9,5), lambda e: tuple(3+sum(e[:i+1]) for i in V))
]:
    A = differences(shape, point)
    vals = list(A.values())
    print(name, "D coefficients: negative/zero/positive",
          *(sum((v<0,v==0,v>0)[i] for v in vals) for i in range(3)),
          "constant", A[(0,)*4], "min positive", min(v for v in vals if v>0),
          "max", max(vals), "total degree", max(sum(e) for e,v in A.items() if v))
```
