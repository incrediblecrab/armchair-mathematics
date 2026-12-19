```python
import itertools as it
import math
from collections import defaultdict
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog, minimize

rng = np.random.default_rng(2460401)
S = np.array([(1,) + s for s in it.product((-1, 1), repeat=4)], dtype=int)
rays = set()
for shape in [(0, 0, 0, 1, 1), (0, 1, 1, 1, 1), (1, 1, 1, 1, 2)]:
    for p in set(it.permutations(shape)):
        for s in it.product((-1, 1), repeat=5):
            h = tuple(i*j for i, j in zip(p, s))
            if next(x for x in h if x) > 0:
                rays.add(h)
R = np.array(sorted(rays), dtype=int)
A = abs(S @ R.T)
heavy = np.max(abs(R), axis=1) == 2
assert A.shape == (16, 140) and sum(heavy) == 80
opts = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)

def lp(c, **kw):
    z = linprog(c, method="highs-ds", options=opts, **kw)
    if not z.success:
        z = linprog(c, method="highs-ipm", options=opts, **kw)
    return z

# Certify individual paired seeds without assuming their ray norms are rational.
# t2 is the squared tilt; each row (x,y,d) denotes the exact unit vector (x,y)/d.
flags = np.array([S[:, 0] == S[:, 1], S[:, 2] == S[:, 3]], dtype=int)
E = np.vstack([np.ones(16, int), flags])
forced = np.array([set(np.flatnonzero(h)) in ({0, 1}, {2, 3}) for h in R])
assert sum(forced) == 4

def paired_certificate(rows, t2, print_cert=False):
    P, Q = t2.numerator, t2.denominator
    L = math.lcm(*(d for x, y, d in rows))
    U = np.array([(x*(L//d), y*(L//d)) for x, y, d in rows], dtype=object)
    assert all(x*x+y*y == L*L for x, y in U)
    D = (P+Q)*L*L
    target = []
    for i, j in [(0, 1), (2, 3)]:
        x, y = U[i]
        z, w = U[j]
        assert P*x*z + Q*y*w == 0
        target.append((1 + F(Q*x*z + P*y*w, D))/2)
    X, Y = (R @ U).T
    nums = Q*X**2 + P*Y**2
    b = np.sqrt(np.array([n/D for n in nums], dtype=float))
    # Maximize clearance on non-forced rays and on probability nonnegativity.
    B = np.vstack([-A[:, ~forced].T, -np.eye(16)])
    res = lp(np.r_[np.zeros(16), -1.], A_ub=np.c_[B, np.ones(len(B))],
             b_ub=np.r_[-b[~forced], np.zeros(16)], A_eq=np.c_[E, np.zeros(3)],
             b_eq=[1., *map(float, target)], bounds=[(0, None)]*16+[(None, None)])
    if not res.success:
        return "LP unresolved"
    # Round probabilities, then restore both exact pair marginals and total mass.
    K = math.lcm(*(p.denominator for p in target)) * 2**40
    N = np.array([int(round(x*K)) for x in res.x[:16]], dtype=object)
    e0, e1, e2 = np.array([K, *(int(p*K) for p in target)], dtype=object) - E @ N
    for pattern, delta in [((1, 0), e1), ((0, 1), e2), ((0, 0), e0-e1-e2)]:
        ids = np.flatnonzero(np.all(flags.T == pattern, axis=1))
        N[ids[np.argmax(N[ids])]] += delta
    assert list(E @ N) == [K, *(int(p*K) for p in target)]
    gaps = D*(N @ A)**2 - K*K*nums
    if min(N) < 0 or min(gaps) < 0:
        return "rounding unresolved"
    assert all(g == 0 for g in gaps[forced])
    if print_cert:
        print("EXACT POINT: rows", rows, "t^2", t2, "pair agreement", target)
        print("sign counts in lexicographic tail order", N.tolist(), "denominator", K)
        print("minimum squared slack excluding the four forced rays",
              F(min(gaps[~forced]), D*K*K), "tight rays", sum(g == 0 for g in gaps))
    return "exact optimum 1"

print(paired_certificate([(1,0,1),(0,1,1),(4,3,5),(4,-3,5),(5,12,13)], F(9,16), True))

def circle(j, k):
    x, y, d = k*k-j*j, 2*j*k, k*k+j*j
    g = math.gcd(math.gcd(x, y), d)
    return (x//g, y//g, d//g)

points = sorted({circle(j,k) for k in range(2,20) for j in range(1,k)}
                | {circle(1,k) for k in (64,256,1024)})
groups = defaultdict(list)
for u, v in it.combinations(points, 2):
    t2 = F(u[1]*v[1], u[0]*v[0])
    if t2 <= 1:
        groups[t2].append((u,v))
keys = sorted(groups)
multi = [k for k in keys if len(groups[k]) > 1]
exact_stats = defaultdict(int)
flip = lambda u: (u[0], -u[1], u[2])
for pool in [keys, multi]:
    if not pool:
        continue
    for ix in np.linspace(0, len(pool)-1, min(96,len(pool)), dtype=int):
        k = pool[ix]
        (u,v), (z,w) = groups[k][0], groups[k][-1]
        for fifth in [points[len(points)//3], points[2*len(points)//3]]:
            rows = [u,flip(v),flip(z),w,fifth]
            if len(set(rows)) == 5:
                exact_stats[paired_certificate(rows,k)] += 1
print("exact paired tests", dict(exact_stats), "squared tilt range available", keys[0], keys[-1])

# Full separator LP; a secondary LP forces some 11112 mass so that the
# known CHSH optimum does not mask other useful directions during refinement.
allB = A.astype(float)
altB = np.vstack([allB, -heavy.astype(float)])
def solve(b, secondary=False):
    z = lp(-b, A_ub=altB if secondary else allB,
           b_ub=np.r_[np.ones(16), -0.125] if secondary else np.ones(16))
    if not z.success:
        raise RuntimeError(z.message)
    return -z.fun, z.x

def geometry(th,t):
    U = np.column_stack([np.cos(th), np.sin(th)])
    W = np.array([1., t])/math.hypot(1.,t)
    Z = (R @ U)*W
    return U, W, Z, np.hypot(Z[:,0], Z[:,1])

def ratunit(x,y):
    if x == 0 and y == 0:
        return (F(1), F(0))
    n = math.hypot(x,y)
    s = 1 if x >= 0 else -1
    k = F(float(s*y/(n+s*x))).limit_denominator(10**8)
    return (s*(1-k*k)/(1+k*k), s*2*k/(1+k*k))

def check_candidate(th,t,lam):
    U,W,Z,b = geometry(th,t)
    Uq = np.array([ratunit(*u) for u in U], dtype=object)
    ids = np.flatnonzero(lam > 1e-12)
    lq = np.array([F(float(lam[i])).limit_denominator(10**8) for i in ids], dtype=object)
    M = R[ids].T*lq
    Vq = np.array([ratunit(*z) for z in Z[ids]], dtype=object)
    assert all(x*x+y*y == 1 for x,y in it.chain(Uq,Vq))
    H = Uq.T @ M @ Vq
    norm2, beta = sum(H.flat**2) if False else sum(v*v for v in H.flat), max(abs(S @ M).sum(axis=1))
    if norm2 > beta*beta:
        print("EXACT COUNTEREXAMPLE: columns (h,lambda)", list(zip(R[ids].tolist(),map(str,lq))))
        print("U", Uq.tolist(), "V", Vq.tolist(), "H", H.tolist(),
              "Frobenius squared", norm2, "beta_C", beta, flush=True)
        raise SystemExit

stats = defaultdict(list)
seeds = {}
tilts = [1., .9, .75, .55, 5/12, .25, .125, .0625, .02, .005, .001]
def test(th,t,kind,save=True):
    b = geometry(th,t)[3]
    val, lam = solve(b)
    if val > 1+5e-13:
        check_candidate(th,t,lam)
    alt, lalt = solve(b,True)
    if alt > 1+5e-13:
        check_candidate(th,t,lalt)
    stats[kind].append((val,alt))
    key = (kind,t)
    if save and (key not in seeds or alt > seeds[key][0]):
        seeds[key] = (alt, th.copy())
    return alt,lalt

for t in tilts:
    for j in range(64):
        ang = rng.uniform(-np.pi/2,np.pi/2,3)
        ang[:2] = np.arctan(t**rng.uniform(0,2,2)*np.tan(ang[:2]))
        a,c,f = ang
        partner = lambda x: math.atan2(t*t*math.cos(x), -math.sin(x))
        th = np.array([a,partner(a),c,partner(c),f])
        test(th,t,"paired")
        test(th + rng.normal(size=5)*10**rng.uniform(-4,-.35),t,"perturbed")
        free = rng.uniform(-np.pi/2,np.pi/2,5)
        if j%2:
            free = np.arctan(t**rng.uniform(0,2,5)*np.tan(free))
        test(free,t,"free")

for (kind,t),(_,th) in seeds.items():
    for step in range(6):
        prev,lam = test(th,t,"refined",False)
        ids = lam > 1e-12
        h, weights = R[ids], lam[ids]
        w2 = np.array([1,t*t])/(1+t*t)
        def fun(x):
            u = np.column_stack([np.cos(x),np.sin(x)])
            p = h @ u
            n = np.sqrt((p*p) @ w2)
            grad_u = h.T @ ((weights/np.maximum(n,1e-30))[:,None]*p*w2)
            return -weights @ n, grad_u[:,0]*u[:,1]-grad_u[:,1]*u[:,0]
        opt = minimize(fun,th,jac=True,method="L-BFGS-B",
                       options=dict(maxiter=120,ftol=1e-15,gtol=1e-11))
        th = opt.x
        if -opt.fun-prev < 1e-11:
            break
    test(th,t,"refined",False)

for kind, data in stats.items():
    full, alt = np.array(data).T
    print(kind, "count",len(full),"full LP range", (min(full),max(full)),
          "forced-11112 median/max", (np.median(alt),max(alt)))
print("best forced-11112 score before refinement by tilt (paired / perturbed / free)")
for t in tilts:
    print(t, *(round(seeds[k,t][0],12) for k in ("paired","perturbed","free")))
```
