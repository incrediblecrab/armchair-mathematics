```python
from collections import defaultdict, deque
from itertools import product
from functools import lru_cache
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

q = S.symbols("q")
I = S.eye(4)
A = S.Matrix([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
tau = I[:,[2,1,3,0]]
ref = [I-I[:,i]*A[i,:] for i in range(4)]
W = {tuple(I): I}
queue = deque([I])
while queue:
    w = queue.popleft()
    for r in ref:
        v = w*r
        if tuple(v) not in W:
            W[tuple(v)] = v
            queue.append(v)
assert len(W) == 192
def orient(x):
    x = tuple(x)
    return x if next(t for t in x if t) > 0 else tuple(-t for t in x)
roots = sorted({orient(A[0,:]*w) for w in W.values()})
assert len(roots) == 12
remaining = {tuple(w*tau):w*tau for w in W.values()}
pairs = [(w,w.inv()) for w in W.values()]
reps = []
while remaining:
    u = next(iter(remaining.values()))
    orbit = {tuple(w*u*v) for w,v in pairs}
    reps.append((u,192//len(orbit)))
    for k in orbit:
        del remaining[k]

@lru_cache(None)
def root_data(sub):
    R = S.Matrix([roots[j] for j in sub]) if sub else S.zeros(0,4)
    if sub:
        snf = smith_normal_form(R,domain=S.ZZ)
        tors = [abs(snf[i,i]) for i in range(min(snf.shape)) if snf[i,i]]
        assert all(t in (1,2) for t in tors), (sub,tors)
    ns = R.nullspace()
    V = S.Matrix.hstack(*ns) if ns else S.zeros(4,0)
    piv = list(V.T.rref()[1])
    return R, V, piv

good = defaultdict(lambda: S.S.Zero)
all_series = defaultdict(lambda: S.S.Zero)
all_mult = S.S.Zero
for u,h in reps:
    perm = [roots.index(orient(S.Matrix([a])*u)) for a in roots]
    orbits = []
    left = set(range(12))
    while left:
        j = next(iter(left))
        cycle = []
        while j in left:
            cycle.append(j)
            left.remove(j)
            j = perm[j]
        orbits.append(cycle)
    counts, keys = [], []
    for mask in range(1<<len(orbits)):
        sub = tuple(sorted(j for i,cy in enumerate(orbits) if mask>>i&1 for j in cy))
        R,V,piv = root_data(sub)
        if piv:
            induced = V[piv,:].inv()*(u*V)[piv,:]
            conn = induced.charpoly(q).as_expr()
        else:
            conn = S.S.One
        # The annihilator of R is diagonalizable with elementary-2 component
        # group (Smith check above). Its fixed component factor is independent
        # of odd q. Evaluate it exactly once by the full lattice index at 3.
        index = abs(hermite_normal_form((3*u-I).col_join(R).T).det())
        factor = S.cancel(index/conn.subs(q,3))
        assert factor.is_Integer and factor > 0
        z = S.expand(factor*conn)
        counts.append(z)
        keys.append((len(sub),4-V.cols,z))
    # Boolean inversion: from "at least these root orbits vanish" to "exactly".
    for i in range(len(orbits)):
        for mask in range(len(counts)):
            if not (mask>>i)&1:
                counts[mask] = S.expand(counts[mask]-counts[mask|(1<<i)])
    n = u.charpoly(q).as_expr()
    assert S.expand(sum(counts)-n) == 0
    regular = 0
    for cnt,(r,rank,z) in zip(counts,keys):
        if cnt == 0:
            continue
        all_mult += cnt/h
        # Each F-stable maximal torus containing s belongs to C(s).
        # The number of such tori is the number of unipotents of C(s).
        all_series[r,rank,z] += cnt/(h*n)
        if z.subs(q,3)%2:
            good[r,rank,z] += cnt/h
            if r == 0:
                regular += cnt
    print("torus",S.factor(n),"relative Weyl order",h,
          "regular odd count",S.factor(regular))
assert S.cancel(sum(all_series.values())) == 1
assert S.expand(all_mult-q**4) == 0
print("normalized semisimple-plus-unipotent mass = 1; semisimple classes =",S.expand(all_mult))
print("semisimple series with odd rational center of C(s):")
for (r,d,z),v in sorted(good.items(),key=lambda item:str(item[0])):
    print("positive roots",r,"root rank",d,"|Z(C(s))^F|",S.factor(z),
          "semisimple class multiplicity",S.factor(v))
reg = S.factor(sum(m/z for (r,d,z),m in good.items() if not r))
print("regular odd mass at 3:",reg.subs(q,3))
num,den = S.fraction(S.factor(reg-S.Rational(89,325)))
print("regular-only sign certificate, numerator and denominator at q=x+3, ascending coefficients:")
for p in (num,den):
    print(S.Poly(p.subs(q,q+3),q).all_coeffs()[::-1])
```
