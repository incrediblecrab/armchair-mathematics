```python
from itertools import product
from collections import Counter
import sympy as sp

edges = [tuple(sorted((i, (i+1) % 6))) for i in range(6)]
edges += [(i, i+3) for i in range(3)]

def rank(t):
    parent = list(range(6))
    size, ec = [1]*6, [0]*6
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for (i, j), d in zip(edges, t):
        if d:
            a, b = root(i), root(j)
            if a != b:
                parent[b] = a
                size[a] += size[b]
                ec[a] += ec[b]
            ec[a] += d
    return 6 - sum(parent[i] == i and ec[i] == size[i]-1 for i in range(6))

R = {t: rank(t) for t in product(range(3), repeat=9)}
flats = sorted((t for t, r in R.items()
                if all(R[t[:i]+(d+1,)+t[i+1:]] > r
                       for i, d in enumerate(t) if d < 2)),
               key=lambda t: (R[t], t))
perms = [[edges.index(tuple(sorted(((s*i+k) % 6, (s*j+k) % 6))))
          for i, j in edges] for s in (1, -1) for k in range(6)]
reps, orbit = [], {}
for t in flats:
    if t not in orbit:
        j = len(reps)
        reps.append(t)
        for p in perms:
            orbit[tuple(t[i] for i in p)] = j
assert len(orbit) == len(flats)
ranks = [R[b] for b in reps]

def masks(t):
    return (sum(1 << i for i,d in enumerate(t) if d),
            sum(1 << i for i,d in enumerate(t) if d == 2))

children = [(orbit[a], R[a], *masks(a)) for a in flats]
links = []
for b in reps:
    bs, bf = masks(b)
    c = Counter()
    for j, r, a_s, af in children:
        if r < R[b] and not (a_s & ~bs or af & ~bf):
            choices = (a_s ^ af) & bf
            c[j, (choices & 63).bit_count(), (choices >> 6).bit_count()] += 1
    links.append(c)

print("Flat types by rank:", [sum(R[t] == k for t in flats) for k in range(7)])
print("Dihedral orbits by rank:", [ranks.count(k) for k in range(7)])

def containment(m,n):
    rows = []
    for c in links:
        w = Counter()
        for (j,p,q), mult in c.items():
            w[j] += mult*m**p*n**q
        rows.append(w)
    return rows

def gamma(m,n):
    rows = containment(m,n)
    flags = [{0:1}]
    for i, w in enumerate(rows[1:], 1):
        bit = 1 << (ranks[i]-1) if ranks[i] < 6 else 0
        f = Counter()
        for j, count in w.items():
            for S, a in flags[j].items():
                f[S | bit] += count*a
        flags.append(f)
    beta = [flags[-1][S] for S in range(32)]
    assert beta[0] == 1 and beta[1] == 6*m + 3*n
    for bit in (1,2,4,8,16):
        for S in range(32):
            if S & bit:
                beta[S] -= beta[S ^ bit]
    assert min(beta) >= 0
    return tuple(sum(beta[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == k)
                 for k in range(3))

def kernel_check(m,n,g):
    # With U_ab=(-x)^d*zeta_ab and V_ab=(-1)^d*zeta_ab,
    # (chi^rev)^sgn=U^{-1}V, so H*=((V-xU)/(1-x))^{-1}U.
    rows = containment(m,n)
    for x in (0,2,3):
        q = [1]
        for i, w in enumerate(rows[1:], 1):
            total = 0
            for j, count in w.items():
                d = ranks[i]-ranks[j]
                total += q[j]*count*(-1)**d*sum(x**k for k in range(d+1))
            q.append(-total)
        h = q[-1] + sum(q[j]*w*(-x)**(6-ranks[j]) for j,w in rows[-1].items())
        assert h == sum(g[k]*x**k*(1+x)**(5-2*k) for k in range(3))

grid = {(m,n): gamma(m,n) for m in range(2,9) for n in range(2,6)}
u,v = sp.symbols("u v")  # u=m-2, v=n-2
I = sp.Matrix(7,7,lambda a,b: a**b).inv()
J = sp.Matrix(4,4,lambda a,b: a**b).inv().T
G = []
for k in range(3):
    C = I * sp.Matrix(7,4,lambda a,b: grid[int(a)+2,int(b)+2][k]) * J
    assert all(c.is_Integer for c in C)
    G.append(sp.Poly.from_dict({(i,j): C[i,j] for i in range(7)
                                for j in range(4) if C[i,j]}, (u,v), domain=sp.ZZ))
    print("gamma", k, "rows indexed by power of m-2; columns by power of n-2:",
          C.tolist())
D = G[1]**2 - 4*G[0]*G[2]
for m,n in ((2,2),(8,5),(11,7)):
    g = gamma(m,n)
    assert g == tuple(int(p.eval({u:m-2,v:n-2})) for p in G)
    kernel_check(m,n,g)
    print("direct (m,n), gamma, discriminant:", (m,n), g, g[1]**2-4*g[0]*g[2])
print("shifted D: degrees, nonzero terms, minimum nonzero coefficient, constant:",
      D.degree_list(), len(D.terms()), min(D.coeffs()), D.coeff_monomial(1))
if min(D.coeffs()) >= 0 and D.coeff_monomial(1) > 0:
    print("Certificate: D>0 on the entire quadrant m,n>=2; no negative intervals.")
else:
    for n in [*range(2,51),64,100,256,1024,10**6]:
        P = sp.Poly(D.as_expr().subs(v,n-2),u)
        boxes = P.intervals(inf=0, eps=sp.Rational(1,16))
        tests = {0,1}
        for (a,b), mult in boxes:
            t = int(sp.floor(a))
            tests.update(range(max(0,t-1),t+4))
        bad = [int(t+2) for t in sorted(tests) if P.eval(t)<0]
        if n <= 6 or bad:
            print("n, nonnegative u-root intervals, candidate m:", n, boxes, bad)
        if bad:
            m = bad[0]
            g = gamma(m,n)
            kernel_check(m,n,g)
            print("direct candidate:", (m,n), g, g[1]**2-4*g[0]*g[2])
            break
```
