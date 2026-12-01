```python
from math import comb
from itertools import accumulate
import sympy as sp

Q, Y = sp.symbols("q y")

def line_gluings(mmax, q):
    zero, one = 0*q, 0*q+1
    n = max(2, mmax)
    G = [[one]]
    for a in range(1, n+1):
        G.append([one] + [G[a-1][b-1] + q**b*G[a-1][b]
                           for b in range(1, a)] + [one])
    powers = [q**k for k in range(4*mmax+1)]
    H = {(0, 0, 0): [one]}
    for i in range(mmax+1):
        for j in range(i+1):
            for d in range(3):
                r = i+j+d
                if not r:
                    continue
                diff = [zero]*(r+2)
                for u in range(i+1):
                    for v in range(j+1):
                        for e in range(d+1):
                            k = r-u-v-e
                            if not k:
                                continue
                            N = G[i][u]*G[j][v]*G[d][e]*powers[e*(i-u+j-v)]
                            c = N if k % 2 else -N
                            for b, a in enumerate(H[max(u,v), min(u,v), e]):
                                w = c*a
                                diff[b] += w
                                diff[b+k+1] -= w
                h = list(accumulate(diff))[:r+1]
                h[r] += (-1)**r
                assert h.pop() == zero and h == h[::-1]
                H[i,j,d] = h
    return {m: H[m,m,2] for m in range(2, mmax+1)}

def gamma(h):
    a = h.copy()
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        c = a[k]
        g.append(c)
        for j in range(D-2*k+1):
            a[k+j] -= c*comb(D-2*k,j)
    assert all(v == 0*h[0] for v in a)
    return g

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm_negative(g):
    P = sp.Poly.from_list(g[::-1], Y, domain=sp.ZZ)
    A = P.sqf_part()
    rows = [A, A.diff()]
    while rows[-1].degree() > 0:
        a, b = rows[-2:]
        divisor = b if b.LC() > 0 else -b
        c = (-a.prem(divisor)).primitive()[1]
        assert not c.is_zero
        rows.append(c)
    vminus = variations([sp.sign(p.LC())*(-1)**p.degree() for p in rows])
    vzero = variations([sp.sign(p.TC()) for p in rows])
    return A.degree(), vminus, vzero, A.degree()-(vminus-vzero)

qpoly = sp.Poly(Q, Q, domain=sp.ZZ)
h = line_gluings(2, qpoly)[2]
g = gamma(h)
D = g[1]**2 - 4*g[0]*g[2]
print("m=2 symbolic gamma:", [sp.factor(v.as_expr()) for v in g])
print("m=2 discriminant:", sp.factor(D.as_expr()))
print("D(q+2) coefficients, descending:", D.shift(2).all_coeffs())
print("m=2 q=2 H coefficients, ascending:", [v.eval(2) for v in h])
print("m=2 q=2 discriminant:", D.eval(2), flush=True)

for q in (2,3,4,5,7,8,9,11,13,16,25,32,49,64,101,256):
    checks = []
    for m,h in line_gluings(10, q).items():
        g = gamma(h)
        assert g[0] == q**((m+1)*(m+2)-1) and all(c > 0 for c in g)
        deg, left, right, deficit = sturm_negative(g)
        checks.append((deg, left, right, deficit))
        if deficit:
            print("COUNTEREXAMPLE m,q:", m,q, "H:", h, "gamma:", g,
                  "squarefree degree, V(-inf), V(0), deficit:", checks[-1], flush=True)
            break
    print("q =", q, "m=2..%d" % (len(checks)+1),
          "(sqf degree,V(-inf),V(0),deficit):", checks, flush=True)
    if checks[-1][-1]:
        break
```
