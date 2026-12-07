```python
from itertools import combinations, count, product
from collections import Counter
from math import gcd, lcm
import sympy as sp

Q = sp.Rational
p = tuple(map(Q, (0, 1, -1, 2))) + (Q(-1, 2),)

def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def cross(x, y):
    return tuple(x[(i+1)%3]*y[(i+2)%3] - x[(i+2)%3]*y[(i+1)%3]
                 for i in range(3))

def four_cuts(p, q):
    raw = [(a*a, 2*a, 0) for a in p] + [(1-b*b, 0, 2*b) for b in q]
    den = lcm(*(int(sp.denom(x)) for v in raw for x in v))
    pts = [tuple(int(den*x) for x in v) for v in raw]
    A, B = pts[:len(p)], pts[len(p):]
    allowed, tested, largest = set(), 0, 0
    for a, b in product(set(A), set(B)):
        d = sub(b, a)
        rest = set(pts) - {a, b}
        third = [z for z in rest if cross(d, sub(z, a)) == (0, 0, 0)]
        if third:
            assert len(third) == 1
            allowed.add((p[A.index(a)], q[B.index(b)]))
            continue
        for k in count():
            n = cross(d, (1, k, k*k))
            if n != (0, 0, 0) and all(dot(n, sub(z, a)) for z in rest):
                break
        D = dot(d, d)
        K = 1 + D + 2*max(abs(dot(d, sub(z, a))) for z in pts)
        cuts = {}
        for i, j in product((0, 1), repeat=2):
            def bit(z):
                v = sub(z, a)
                F = K*dot(n, v) + (2*i-1)*D + 2*(j-i)*dot(d, v)
                assert F != 0
                return int(F > 0)
            f, g = tuple(map(bit, A)), tuple(map(bit, B))
            assert all(f[h] == (i if z == a else int(dot(n, sub(z, a)) > 0))
                       for h, z in enumerate(A))
            assert all(g[h] == (j if z == b else int(dot(n, sub(z, a)) > 0))
                       for h, z in enumerate(B))
            cuts[i,j] = (f,g)
        for u, v in product(range(len(A)), range(len(B))):
            mixed = sum((-1)**(i+j)*abs(f[u]-g[v])
                        for (i,j), (f,g) in cuts.items())
            assert mixed == -2*int(A[u] == a and B[v] == b)
        tested += 1
        largest = max(largest, A.count(a)*B.count(b))
    print("isolated slope cells:", tested, "largest mixed-difference rectangle:", largest)
    return allowed

allowed = four_cuts(p, p)
assert four_cuts(p+(Q(1),), p+(Q(2), Q(0))) == allowed
assert allowed == ({(a, Q(0)) for a in p[1:]} | {(Q(0), a) for a in p[1:]})
print("surviving signed P cells:", sorted(allowed))

# Null rays of the subset-cut arrangement restricted to sum(h)=0.
planes = [(0,)+c for c in product((0,1), repeat=4) if any(c)]
rays = set()
for triple in combinations(planes, 3):
    ker = sp.Matrix([(1,)*5, *triple]).nullspace()
    if len(ker) == 1:
        v = ker[0]
        m = lcm(*(int(x.q) for x in v))
        h = tuple(int(m*x) for x in v)
        g = gcd(*h) * (1 if next(x for x in h if x) > 0 else -1)
        rays.add(tuple(x//g for x in h))

# With all surviving P cells still variables, the cut f={0}, g={1,2,3,4}
# has zero RHS and eliminates every positive-mass ray with h[0] != 0.
# Singleton cuts then give w_i=P_i0 >= sum_h lambda_h |h_i| (and transposed).
# The quadratic equality deficit is the sum of these singleton slacks with
# weights 1+p_i^2, plus lambda_h*(T_h-G_h) for each surviving ray, both sides.
remaining = sorted(h for h in rays if h[0] == 0)
tight = []
for h in remaining:
    T = sum(abs(x)*(1+a*a) for x, a in zip(h,p))
    G2 = dot(h, tuple(a*a for a in p))**2 + 4*dot(h,p)**2
    diff = T*T-G2
    assert diff >= 0
    if diff == 0:
        tight.append(h)
print("ray counts (all, after zero-RHS cut, after quadratic equality):",
      len(rays), len(remaining), len(tight))
print("quadratically tight rays per side:", tight)
assert set(tight) == {(0,1,-1,0,0), (0,0,0,1,-1)}

# Verify the remaining four generators separately against every pinned cut.
# The singleton slack for every nonzero slope must vanish on quadratic equality.
for h in tight:
    for f, g in product(product((0,1),repeat=5), repeat=2):
        rhs = sum(abs(x)*abs(y-g[0]) for x,y in zip(h,f))
        assert rhs >= abs(dot(h,f))
        rhsT = sum(abs(x)*abs(y-f[0]) for x,y in zip(h,g))
        assert rhsT >= abs(dot(h,g))

# Exact t^4 coefficient of one normalized generator, free setting aligned.
# Transverse pinned coordinates are ta+t^2*d, tb+t^2*e, t^2*z (opposite anchor).
a = sp.symbols('a', positive=True)
b = -1/a
d,e,z = sp.symbols('d e z', real=True)
simp = sp.factor
X2, Y2 = -(a*a-b*b)/2, a-b
X3, Y3 = -a*d+b*e, d-e
X4 = -(d*d-e*e)/2-(a**4-b**4)/8
N0 = (a-b)**2/2
assert simp(N0**2-X2**2-Y2**2) == 0
N1 = simp((X2*X3+Y2*Y3)/N0)
N2 = simp((X3**2+Y3**2+2*X2*X4-N1**2)/(2*N0))
# N0,N1,N2 expand the free norm after extracting t^2 and before W normalization.
s2 = simp(-(a*a+b*b)/2+N0)
s3 = simp(-a*d-b*e+N1)
s4 = -(d*d+e*e)/2-(a**4+b**4)/8-z*z+(a+b)*z+N2
assert (s2,s3) == (1,0)
c4 = (s4-s2/2+Q(3,4))/2
penalty = ((b*d+a*e)/(a-b))**2 + (z-(a+b)/2)**2
assert simp(c4+penalty/2) == 0
print("normalized generator: c2=c3=0; -2*c4 =", penalty)

# Optimize the shared anchor correction for arbitrary masses on both sides.
A1,A2,B1,B2 = sp.symbols('A1 A2 B1 B2', positive=True)
za,zb = sp.symbols('za zb', real=True)
means = [(v-1/v)/2 for v in (Q(1),Q(2))]
# All non-anchor squares attain zero simultaneously at d=e=0.
cost = sum(w*(x-m)**2/2 for x,ws in [(zb,(A1,A2)),(za,(B1,B2))]
           for w,m in zip(ws,means))
opt = sp.solve([cost.diff(za),cost.diff(zb)], [za,zb], dict=True)[0]
best = -cost.subs(opt)
cert = -Q(9,32)*(A1*A2/(A1+A2)+B1*B2/(B1+B2))
assert simp(best-cert) == 0
print("best c4, normalized generator masses summing to one:", cert)
print("equal masses: anchor corrections", {x:v.subs(dict.fromkeys((A1,A2,B1,B2),Q(1,4)))
                                             for x,v in opt.items()},
      "best c4", best.subs(dict.fromkeys((A1,A2,B1,B2),Q(1,4))))

K = [[0]*7 for _ in range(7)]
for i,j,k in [(1,2,5),(3,4,6)]:
    for u,v,c in [(i,0,1),(j,0,1),(i,k,1),(j,k,-1)]:
        K[u][v] += c
        K[v][u] += c
hist = Counter(Q(sum(abs(dot((1,)+s,col)) for col in zip(*K)),8)
               for s in product((-1,1),repeat=6))
print("equal-mass M=K/8, exact classical scores modulo global sign:", dict(hist))
assert max(hist) == 1
```
