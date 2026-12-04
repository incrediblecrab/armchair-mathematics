```python
from collections import Counter
from functools import cache
from math import gcd, factorial
from fractions import Fraction
import sympy as sp

K, S_MAX = 22, 24
q = sp.symbols("q")

def rot(x, j):
    a, b = x
    return ((a, b), (-b, a-b), (b-a, -a))[j % 3]

def act(x, i, j, k=0):
    y = tuple(rot(v, j*l+k) for l, v in enumerate(x))
    return tuple(y[(l-i) % 3] for l in range(3))

def orbit(x):
    return sorted({act(x, i, j, k) for i in range(3)
                   for j in range(3) for k in range(3)})

B = [orbit(((1, 0), (0, 0), (0, 0))), orbit(((1, 0),)*3)]
lines = [(0, 1), (1, 0), (1, 1), (1, 2)]  # D,S,SD,SD^2

def hull(points):
    ps = sorted(set(points))
    def half(seq):
        h = []
        for p in seq:
            while len(h) >= 2:
                a, b = h[-2:]
                if (b[0]-a[0])*(p[1]-a[1]) > (b[1]-a[1])*(p[0]-a[0]):
                    break
                h.pop()
            h.append(p)
        return h
    return half(ps)[:-1] + half(ps[::-1])[:-1]

def section(vertices, g):
    # Three times the averaged first coordinate; the fixed lattice projects to E.
    ps = []
    for x in vertices:
        y = act(x, *g)
        z = act(y, *g)
        assert act(z, *g) == x
        ps.append(tuple(x[0][i]+y[0][i]+z[0][i] for i in range(2)))
    return hull(ps)

def area(ps):
    return Fraction(sum(a*d-b*c for (a,b),(c,d) in zip(ps, ps[1:]+ps[:1])), 18)

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def mixed_series(R):
    # Triangulate the two-height cone exactly by inserting each ray and
    # coning the visible boundary facets. The input need not be simplicial.
    d = len(R[0])
    seed = tuple(sp.Matrix(R).T.rref()[1])
    assert len(seed) == d
    boundary, cones = {}, []
    def add(T):
        A = sp.Matrix([R[i] for i in T]).T.to_DM()
        I, den = A.inv_den()
        D = abs(int(den))
        adj = [tuple(int(z)*(1 if den > 0 else -1) for z in row)
               for row in I.to_Matrix().tolist()]
        cones.append((T, adj, D, abs(int(A.det()))))
        for j, n in enumerate(adj):
            face = T[:j]+T[j+1:]
            if face in boundary:
                del boundary[face]
            else:
                boundary[face] = n
    add(seed)
    for i, u in enumerate(R):
        if i not in seed:
            for f in [f for f,n in boundary.items() if dot(n,u) < 0]:
                add(tuple(sorted(f+(i,))))

    out = Counter()
    for T, adj, D, index in cones:
        # Perturb into a generic positive combination of seed rays.
        opened = [next(z for z in (dot(n,R[i]) for i in seed) if z) < 0
                  for n in adj]
        residues = {(0,)*d}
        for col in zip(*adj):
            w = tuple(z % D for z in col)
            if w in residues:
                continue
            old = tuple(residues)
            v = w
            while v not in residues:
                residues.update(tuple((a+b) % D for a,b in zip(x,v)) for x in old)
                v = tuple((a+b) % D for a,b in zip(v,w))
        assert len(residues) == index
        weights = [tuple(R[i][j] for i in T) for j in (-2,-1)]
        denoms = tuple(tuple(sorted(v for v in w if v)) for w in weights)
        for x in residues:
            y = tuple(D if a == 0 and op else a for a,op in zip(x,opened))
            heights = [dot(y,w) for w in weights]
            assert all(h % D == 0 for h in heights)
            b,c = (h//D for h in heights)
            assert b < sum(denoms[0]) and c < sum(denoms[1])
            out[(b,c,*denoms)] += 1
    print("cone dimension / maximal cones / box points:", d, len(cones), sum(out.values()))
    return out

@cache
def parts(weights):
    v = [1]+[0]*(K*S_MAX)
    for w in weights:
        for i in range(w,len(v)):
            v[i] += v[i-w]
    return v

def evaluator(R):
    terms = [(b,c,parts(u),parts(v),n) for (b,c,u,v),n in mixed_series(R).items()]
    @cache
    def count(r,h):
        return sum(n*u[r-b]*v[h-c] for b,c,u,v,n in terms if b <= r and c <= h)
    return count

identity_rays = [sum(x,())+(1-j,j) for j,V in enumerate(B) for x in V]
counts = [evaluator(identity_rays)]
areas = []
for g in lines:
    R = []
    for j,V in enumerate(B):
        ps = section(V,g)
        if j == 1:
            areas.append(area(ps))
        for a,b in ps:
            c = gcd(gcd(a,b),3)
            R.append((a//c,b//c,(1-j)*3//c,j*3//c))
    counts.append(evaluator(R))
print("upper fixed-section areas in fixed-lattice coordinates:", areas)

def coeffs(p):
    P = sp.Poly(p,q)
    return [int(P.nth(k)) for k in range(K+1)]

det_id = coeffs((1-q**3)**8)
det_line = coeffs((1-q**3)**2*(1-q**9)**2)
det_center = coeffs((1-q**3)**2*(1+q**3+q**6)**3)

def multiply(D,F):
    return [sum(D[i]*F[k-i] for i in range(k+1)) for k in range(K+1)]

center = multiply(det_center, list(range(1,K+2)))
assert center == coeffs((1+q+q**2)**2*(1+q**3+q**6)**3)

traces, mults = {}, {}
for s in range(1,S_MAX+1):
    tr = []
    for j,C in enumerate(counts):
        F = [sum(C(m-h,h*s) for h in range(m+1)) for m in range(K+1)]
        tr.append(multiply(det_id if j == 0 else det_line,F))
    tr.insert(1,center)
    traces[s] = list(zip(*tr))
    mults[s] = []
    for a,z,*bs in traces[s]:
        b = sum(bs)
        nums = [a+2*z+6*b]+[a+2*z-3*b+9*x for x in bs]+[3*(a-z)]
        assert all(n % 27 == 0 for n in nums)
        mults[s].append(tuple(n//27 for n in nums))

def differences(v):
    ans = []
    while v:
        ans.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return ans

br3 = 1+q+q**2
br9 = sum(q**i for i in range(9))
A6 = 1+57*q+302*q**2+302*q**3+57*q**4+q**5
id_shape = coeffs(q*A6*br3**8)
line_shape = coeffs(q*(1+q)*br3**2*br9**2)
for r in (1,2,3):
    ss = list(range(r,S_MAX+1,3))
    for k in range(K+1):
        for j in (0,2,3,4,5):
            n = 6 if j == 0 else 2
            ds = differences([traces[s][k][j] for s in ss])
            lead = Fraction(ds[n],3**n*factorial(n))
            target = Fraction(81,80)*id_shape[k] if j == 0 else areas[j-2]*line_shape[k]
            assert lead == target and not any(ds[n+1:]), (r,k,j,lead,target)
print("leading trace identities verified on all three residue classes; identity support:",
      [k for k,x in enumerate(id_shape) if x])

# Each upper-ray weight divides 3. Replacing all upper denominators by
# (1-y^3) gives numerator shifts strictly below 3 times the number of
# upper rays, by the box-height assertion. Thus each mixed count at
# (m-h,sh) is polynomial in s on each residue class, degree <= 6.
# The seven Newton coefficients are consequently a certificate for ALL s.
for r in (1,2,3):
    ss = list(range(r,S_MAX+1,3))
    rows = [(k,j,differences([mults[s][k][j] for s in ss]))
            for k in range(1,K+1) for j in range(6)]
    assert all(ds[7] == 0 for _,_,ds in rows)
    minima = [min(ds[i] for _,_,ds in rows) for i in range(7)]
    bad = [(k,j,ds[:7]) for k,j,ds in rows if min(ds[:7]) < 0]
    print("s =",r,"+ 3n: minimum Newton coefficients by order:",minima,
          "rows with a negative Newton coefficient:",len(bad))
    if bad:
        print("first such row:",bad[0])
    print("zero multiplicities at starting s (degree, character type):",
          [(k,j) for k,j,ds in rows if ds[0] == 0])
for s in (1,2,3,6,24):
    print("s =",s,"q^4 traces:",traces[s][4],"multiplicities:",mults[s][4])
print("negative actual multiplicities at sampled parameters:",
      [(s,k,j,v) for s in mults for k,row in enumerate(mults[s])
       for j,v in enumerate(row) if v < 0][:10])
```
