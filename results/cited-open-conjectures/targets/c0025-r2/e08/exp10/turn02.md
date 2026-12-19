```python
from collections import Counter
from fractions import Fraction
from itertools import product, islice
from math import lcm, prod
import numpy as np
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form as hnf, smith_normal_form

x = s.symbols("x")
I = s.eye(6)
C = 2*I
for i,j in [(0,2),(2,3),(1,3),(3,4),(4,5)]:
    C[i,j] = C[j,i] = -1
S = [I-C[:,i]*I[i,:] for i in range(6)]

def orbit(v):
    found = {tuple(v)}
    queue = [v]
    for a in queue:
        for g in S:
            b = g*a
            if tuple(b) not in found:
                found.add(tuple(b))
                queue.append(b)
    return sorted(found)

weights = list(map(s.Matrix, orbit(I[:,0])))
wi = {tuple(v):i for i,v in enumerate(weights)}
roots = [s.Matrix(a) for a in orbit(C[:,0]) if a > (0,)*6]
ri = {tuple(sign*a):i for i,a in enumerate(roots) for sign in (-1,1)}
assert (len(weights),len(roots)) == (27,36)
edges = []
for a in roots:
    b = C.inv()*a
    edges.append([(j,k) for j,v in enumerate(weights)
                  if (k := wi[tuple(v-a*b.dot(v))]) > j])

reps = [
    ("1356",480), ("12346",5184), ("12356",1440), ("13456",4320),
    ("123456",4320), ("12342546",5760), ("123142345465",720),
    ("12342345423456",1440), ("123142314542314565423456",80)
]

def polynomial_data(word):
    M = I
    for ch in word:
        M = S[int(ch)-1]*M
    p = [wi[tuple(M*v)] for v in weights]
    assert all(j != pj for j,pj in enumerate(p))
    w = [ri[tuple(M*a)] for a in roots]
    orbs, used = [], set()
    for j in range(36):
        if j in used:
            continue
        orb = []
        while j not in used:
            used.add(j)
            orb.append(j)
            j = w[j]
        orbs.append(orb)
    blocks = [s.Matrix.hstack(*(roots[j] for j in orb)) for orb in orbs]
    orb_edges = [[edge for j in orb for edge in edges[j]] for orb in orbs]

    def hit(mask):
        par = list(range(27))
        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a
        for j,es in enumerate(orb_edges):
            if mask & (1<<j):
                for a,b in es:
                    par[find(a)] = find(b)
        return int(any(find(i) == find(v) for i,v in enumerate(p)))

    zero = s.ImmutableMatrix(s.zeros(6,0))
    queue = [zero]
    seen = {zero}
    lattices = {}
    for L in queue:
        mask = 0
        for j,A in enumerate(blocks):
            B = s.ImmutableMatrix(hnf(L.row_join(A)))
            if B == L:
                mask |= 1<<j
            elif B not in seen:
                seen.add(B)
                queue.append(B)
        assert mask not in lattices
        lattices[mask] = L

    terms = {}
    period = 3
    for m in sorted(lattices,key=int.bit_count):
        c = hit(m) - sum(v for a,v in terms.items() if a&m == a)
        if c:
            terms[m] = c
            L = lattices[m]
            smith = smith_normal_form(L,domain=s.ZZ)
            period = lcm(period,abs(int(smith[L.cols-1,L.cols-1])))

    T = s.Poly(M.charpoly(x).as_expr(),x)
    hit_polys = {}
    for h in range(1,period,3):
        data = []
        for j in range(7):
            q = h + (j+1)*period
            F = q*I-M
            count = sum(c*prod(hnf(F.row_join(lattices[m])).diagonal())
                        for m,c in terms.items())
            data.append((q,int(count)))
        # Every index is a polynomial of degree <= 6 on this residue:
        # det(q-w on X/sat(L)) times |coker(q-w on sat(L)/L)|.
        H = s.Poly(s.interpolate(data,x),x)
        assert H.degree() < 6
        hit_polys[h] = H

    # Independent check: visit every point of the dual finite torus.
    for q in (4,7):
        A = (q*I-M).T
        den = int(A.det())
        diag = list(map(int,hnf(A).diagonal()))
        adj = A.adjugate()
        B = np.array((s.Matrix.hstack(*(roots[o[0]] for o in orbs)).T
                      * adj).T.tolist(),dtype=np.int64)
        bit = 1 << np.arange(len(orbs),dtype=np.int64)
        it = product(*(range(d) for d in diag))
        hist = Counter()
        while batch := list(islice(it,8192)):
            masks = ((np.asarray(batch,dtype=np.int64) @ B) % den == 0) @ bit
            u,n = np.unique(masks,return_counts=True)
            hist.update(dict(zip(map(int,u),map(int,n))))
        assert sum(hist.values()) == den == T.eval(q)
        count = sum(n*hit(m) for m,n in hist.items())
        assert count == hit_polys[q%period].eval(q)
    return T,period,hit_polys

rows = []
for word,size in reps:
    T,period,H = polynomial_data(word)
    print("word, |C_W|, torus order, period, hit polynomials:",
          word,51840//size,s.factor(T.as_expr()),period,
          [(h,s.factor(P.as_expr())) for h,P in H.items()],flush=True)
    rows.append((size,T,period,H))

period = lcm(*(p for _,_,p,_ in rows))
for h in range(1,period,3):
    delta = s.cancel(sum(n*(1-H[h%p].as_expr()/T.as_expr())
                         for n,T,p,H in rows)/51840)
    raw = []
    for _,T,p,H in rows:
        P = H[h%p]
        a = (P*T.diff()-P.diff()*T).shift(4)
        raw.append((a.degree(),min(a.all_coeffs())))
    print("branch, degree/min coefficient of each shifted derivative numerator:",h,raw)
    f,g = s.fraction(delta)
    deriv = s.Poly(s.diff(f,x)*g-f*s.diff(g,x),x).shift(4)
    print("aggregate derivative: degree, min coefficient, all strictly positive:",
          deriv.degree(),min(deriv.all_coeffs()),all(c>0 for c in deriv.all_coeffs()))
    print("delta(4), delta(7), limit:",delta.subs(x,4),delta.subs(x,7),s.Limit(delta,x,s.oo).doit())
```
