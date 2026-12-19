```python
from collections import Counter
import numpy as np
import sympy as s
from sympy.matrices.normalforms import smith_normal_form

# Count semisimple classes symbolically for every odd q, without
# extrapolating multiplicities from the two numerical tables.
q, x = s.symbols("q x")
I = np.eye(4, dtype=int)
A = np.array([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
def key(m):
    return tuple(map(int, m.flat))
def closure(gens):
    queue, seen = [I], {key(I)}
    for w in queue:
        for a in gens:
            v = w @ a
            if key(v) not in seen:
                queue.append(v)
                seen.add(key(v))
    return np.array(queue)
def reflect(a):
    return I - np.outer(a, a @ A)

W = closure([reflect(a) for a in I])
inv = {key(w): np.array(s.Matrix(w).inv(), dtype=int) for w in W}
Wi = np.array([inv[key(w)] for w in W])
tau = I[:,[2,1,3,0]]
seen, reps = set(), []
for h in W @ tau:
    if key(h) not in seen:
        reps.append(h)
        seen.update(key(v) for v in W @ h @ Wi)
R = np.array(sorted({tuple(w[:,0]) for w in W if np.all(w[:,0] >= 0)}))
assert (len(W),len(reps),len(R)) == (192,7,12)

def det1(M):
    return s.expand(q**M.rows * M.charpoly(x).as_expr().subs(x,1/q))

def points3(h):
    B = s.Matrix(3*h-I)
    d = abs(int(B.det()))
    cols = np.array(B.adjugate(), dtype=int).T
    pts, seen = [(0,0,0,0)], {(0,0,0,0)}
    for t in pts:
        for u in (cols+t) % d:
            k = tuple(u)
            if k not in seen:
                pts.append(k)
                seen.add(k)
    assert len(pts) == d
    return d,np.array(pts)

rows = Counter()
for h in reps:
    H = s.Matrix(h)
    full_det = det1(H)
    d, T = points3(h)
    rootvals = (T @ A @ R.T) % d
    remaining = set(range(len(R)))
    orbits = []
    while remaining:
        a = R[min(remaining)].copy()
        orb = set()
        while True:
            i = next(i for i,b in enumerate(R) if np.array_equal(a,b))
            if i in orb:
                break
            orb.add(i)
            a = h @ a
            if np.all(a <= 0):
                a = -a
        orbits.append(sorted(orb))
        remaining -= orb

    k = len(orbits)
    intersections, indices = [], []
    for mask in range(1<<k):
        idx = sorted(i for j,o in enumerate(orbits) if mask>>j & 1 for i in o)
        indices.append(idx)
        lattice = s.Matrix(R[idx] @ A)
        if idx:
            snf = smith_normal_form(lattice,domain=s.ZZ)
            assert all(abs(int(t)) in (0,1,2) for t in snf.diagonal())
            B = s.Matrix.vstack(*lattice.rowspace())
            piv = list(B.rref()[1])
            action = (B*H)[:,piv] * B[:,piv].inv()
            P = s.cancel(full_det/det1(action))
        else:
            P = full_det
        if P.subs(q,3) < 0:
            P = -P
        # The torsion in the quotient character lattice has exponent
        # at most 2. Frobenius therefore has the same torsion action
        # for every odd q; one exact specialization fixes this factor.
        count3 = int(np.all(rootvals[:,idx] == 0,axis=1).sum())
        e = s.Integer(count3)/P.subs(q,3)
        assert e.is_Integer and e > 0
        intersections.append(s.expand(e*P))

    exact = intersections.copy()
    for j in range(k):
        for mask in range(1<<k):
            if not (mask>>j & 1):
                exact[mask] -= exact[mask | (1<<j)]
    normalizer = sum(np.array_equal(w@h,h@w) for w in W)
    for mask,count in enumerate(exact):
        count = s.expand(count)
        if not count:
            continue
        idx = indices[mask]
        P = R[idx]
        V = closure([reflect(a) for a in P])
        # Count each s only in the maximally split torus of C(s):
        # these tori form a single C(s)^F-conjugacy class.
        for u in V:
            b = inv[key(u)] @ h @ u
            if np.all(P @ b.T >= 0):
                break
        else:
            continue
        fixed = [v for v in V if np.array_equal(v@b,b@v)]
        bruhat = sum(q**int(np.all(P@v.T <= 0,axis=1).sum()) for v in fixed)
        c = s.factor(intersections[0]*q**len(idx)*bruhat)
        z = s.factor(intersections[mask])
        rows[len(idx),c,z] += count*len(fixed)/normalizer

rows = {k:s.factor(m) for k,m in rows.items() if s.expand(m) != 0}
assert s.expand(sum(rows.values())-q**4) == 0
mass = s.cancel(sum(m*q**(2*n)/c for (n,c,z),m in rows.items()))
assert mass == 1
print("Generic semisimple rows (N, |C(s)|, rational center, multiplicity):")
for (n,c,z),m in sorted(rows.items(),key=lambda t:(t[0][0],t[0][1].subs(q,5))):
    print(n,c,z,m,sep=" ; ")
print("Unrestricted Jordan mass:",mass)

G = q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1)
reg = mixed = 0
for (n,c,z),m in rows.items():
    if int(z.subs(q,3)) % 2:
        if n == 0:
            reg += m/c
        elif n == 3:
            mixed += m/(q**2*z)  # regular unipotent in the A2 factor
        else:
            assert n == 12
delta = s.factor(reg+mixed+q**-4+q**-6)
print("Odd regular semisimple mass:",s.factor(reg))
print("Odd mixed mass:",s.factor(mixed))
print("Full delta:",delta)
print("Limit:",s.limit(delta,q,s.oo))
# Positive coefficients after shifting q by 3 certify the sign on q>=3.
for name,expr in [("regular excess",reg-s.Rational(89,325)),
                  ("full excess over limit",delta-s.Rational(1,3)),
                  ("negative derivative",-s.diff(delta,q))]:
    num,den = s.fraction(s.cancel(expr))
    sign = s.sign(den.subs(q,3))
    cert = [s.Poly((sign*p).subs(q,x+3),x).all_coeffs() for p in (num,den)]
    print(name,"shifted numerator/denominator minimum coefficients:",
          [min(a) for a in cert])
for v in [3,5,7,9,11]:
    val = delta.subs(q,v)
    g = G.subs(q,v)
    print("q, delta, D, 325D-89|G|:",v,val,g*val,g*(325*val-89))
```
