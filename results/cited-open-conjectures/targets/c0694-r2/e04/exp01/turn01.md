```python
from collections import Counter
from itertools import combinations
from math import factorial, gcd, lcm, prod
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import hermite_normal_form
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

n = 16
def parts(s, cap):
    if s == 0:
        yield ()
    for k in range(min(s, cap), 0, -1):
        for r in parts(s-k, k):
            yield (k,) + r

def size(p):
    return factorial(n) // prod(k**m * factorial(m) for k,m in Counter(p).items())

def representative(p):
    f = []
    for k in p:
        i = len(f)
        f.extend([*range(i+1, i+k), i])
    return f

def cycle_type(f):
    seen = set()
    a = []
    for i in range(len(f)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = f[j], k+1
            a.append(k)
    return tuple(sorted(a, reverse=True))

P = list(parts(n, n))
E = sorted((p for p in P if (n-len(p)) % 2 == 0), key=lambda p: (-size(p), p))
D = [p for p in P if (n-len(p)) % 2]
di = {p:i for i,p in enumerate(D)}
M = sp.zeros(len(D), len(E))
for j,p in enumerate(E):
    f = representative(p)
    for a,b in combinations(range(n), 2):
        f[a], f[b] = f[b], f[a]  # image list of (a b)f, acting on the right
        M[di[cycle_type(f)], j] += 1
        f[a], f[b] = f[b], f[a]
s = sp.Matrix([size(p) for p in E])
b = sp.Matrix([size(p) for p in D])
assert M*s == 120*b and all(sum(M[:,j]) == 120 for j in range(len(E)))

# Identity normalization. The transposition row then forces both other counts to zero.
fixed = {(1,)*16:1, (3,)+(1,)*13:0, (2,2)+(1,)*12:0}
A, h = M.copy(), b.copy()
for p,v in fixed.items():
    row = sp.zeros(1, len(E))
    row[E.index(p)] = 1
    A, h = A.col_join(row), h.col_join(sp.Matrix([v]))

num, den, piv = DomainMatrix.from_Matrix(A.row_join(h)).to_field().rref_den()
R = num.to_Matrix() / sp.sympify(den)
print("class matrix", M.shape, "augmented rank after normalization", len(piv))
if len(E) in piv:
    print("INFEASIBLE over Q: augmented column is a pivot")
else:
    free = [j for j in range(len(E)) if j not in piv]
    d = len(free)
    C, u = sp.zeros(len(E), d), sp.zeros(len(E), 1)
    for k,j in enumerate(free):
        C[j,k] = 1
    for i,j in enumerate(piv):
        u[j] = R[i,-1]
        for k,f in enumerate(free):
            C[j,k] = -R[i,f]
    assert A*u == h and A*C == sp.zeros(A.rows, d)
    print("free cycle types (1-cycles omitted)", [tuple(k for k in E[j] if k>1) for j in free])

    # Exact congruence intersection: free counts = off + L*z, z integral.
    off, L = sp.zeros(d,1), sp.eye(d)
    impossible = False
    for i,p in enumerate(E):
        row = C[i,:]*L
        v = (C[i,:]*off)[0] + u[i]
        m = lcm(*(int(sp.denom(t)) for t in [v,*row]))
        if m == 1:
            continue
        c = [int(m*t) % m for t in row]
        rhs = -int(m*v) % m
        g = gcd(m, *c)
        if rhs % g:
            print("INTEGER OBSTRUCTION", p, "modulus", m, "coefficients", c, "rhs", rhs, "gcd", g)
            impossible = True
            break
        if not any(c):
            continue
        T = sp.eye(d)
        for k in range(1,d):
            if c[k] == 0:
                continue
            a0, ak = c[0], c[k]
            z0, zk, g0 = map(int, sp.gcdex(a0, ak))
            v0, vk = T[:,0], T[:,k]
            T[:,0], T[:,k] = z0*v0 + zk*vk, (-ak//g0)*v0 + (a0//g0)*vk
            c[0], c[k] = g0, 0
        mod = m // g
        z = (rhs//g * pow(c[0]//g, -1, mod)) % mod if mod > 1 else 0
        L = L*T
        off += z*L[:,0]
        L[:,0] *= mod
        L = hermite_normal_form(L)
        off -= L*(L.inv()*off).applyfunc(sp.floor)

    if not impossible:
        V, w = C*L, u+C*off
        assert all(t.is_Integer for t in [*V,*w])
        print("integer lattice offset", list(off), "basis", L.tolist())
        if d:
            rows, lo, hi = [], [], []
            for i in range(len(E)):
                v = [int(t) for t in V[i,:]]
                scale = max(map(abs,v))
                if scale:
                    rows.append([t/scale for t in v])
                    lo.append(-int(w[i])/scale)
                    hi.append(int(s[i]-w[i])/scale)
                else:
                    assert 0 <= w[i] <= s[i], ("fixed count outside bounds", E[i], w[i])
            res = milp(np.zeros(d), integrality=np.ones(d), bounds=Bounds(-np.inf,np.inf),
                       constraints=LinearConstraint(rows,lo,hi), options={"time_limit":25})
            print("bounded search", res.message)
            x = None if res.x is None else w+V*sp.Matrix([round(t) for t in res.x])
        else:
            x = w
        if x is not None and A*x == h and all(t.is_Integer and 0<=t<=q for t,q in zip(x,s)):
            print("EXACT CLASS WITNESS: free counts", [int(x[j]) for j in free],
                  "total centers", sum(x), "max absolute coverage residual", max(map(abs,M*x-b)))
            for p in [(5,)+(1,)*11, (4,2)+(1,)*10]:
                print("count", tuple(k for k in p if k>1), x[E.index(p)])
        else:
            print("No verified bounded witness; numerical solver status is not a certificate.")
```
