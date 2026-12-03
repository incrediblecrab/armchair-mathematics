```python
from functools import cache
from fractions import Fraction as F
from math import comb
from pathlib import Path
import gzip, json, tempfile
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@cache
def L(n, r):
    return sum(C(n, k) for k in range(r + 1))

def K(n, t):
    if t == 0:
        return 1 << n
    r, e = divmod(n - t, 2)
    return (1 << e) * L(t + 2*r, r)

@cache
def product(n, p, q):
    if n < p + q:
        return 0
    if min(p, q) == 0:
        return K(n, max(p, q))
    return max(K(m, p) * K(n-m, q) for m in range(p, n-q+1))

@cache
def paths(d):
    masks = np.arange(1 << d, dtype=np.int32)
    pref = np.zeros((d+1, len(masks)), dtype=np.int8)
    peak = pref[0].copy()
    for j in range(1, d+1):
        pref[j] = pref[j-1] + ((masks >> (j-1)) & 1)
        np.maximum(peak, 2*pref[j]-j, out=peak)
    return pref, peak

@cache
def eligible(d, a, b, seed):
    pref, peak = paths(d)
    ok = (peak >= 2*a) & (peak >= 2*pref[d]+2*b-d)
    if seed is not None:
        r, e = seed
        k = 2*r+e
        # The pair surplus against [k] attains its maximum at k.
        ok &= (pref[k] >= a+r) & (pref[d]-pref[k] <= d//2-r+1-e-b)
    return int(np.count_nonzero(ok))

def dot(a, b):
    return sum(x*y for x, y in zip(a, b) if x and y)

certs = {}
target = (25, 4, 4)

def upper(n, p, q):
    return independent(n, min(p,q), max(p,q))

@cache
def independent(n, p, q):
    if n < p+q:
        return 0
    if p == 0:
        return K(n, q)
    if p == 1:
        return K(n-1, q)  # Equation (1.1), in counts.
    return branches(n, p, q, upper, "certified")

def branches(n, p, q, rhs, mode):
    d = n-p-q
    assert d % 2 == 1
    s, B = d//2, product(n,p,q)
    verbose = (n,p,q) == target
    layers = [(a,b) for a in range(min(p,s)+1)
                     for b in range(min(q,s-a)+1) if a+b < s]
    w = [C(p,a)*C(q,b) for a,b in layers]
    radii = list(range(max(0,s-q), min(p,s)+1))
    # Two-top branches: same-radius edges are contained in product r.
    # For adjacent radii the two values of the intervening bit give this sum.
    for r in radii:
        if r+1 in radii:
            t = s-r
            u, v = p+2*r+1, q+2*t-1
            assert L(u,r)*L(v,t) + L(u,r+1)*L(v,t-1) <= B

    H = [rhs(d,2*a,2*b) for a,b in layers]
    rows = None
    state = []
    best = B
    for seed in [None] + [(r,e) for r in radii for e in (0,1)]:
        cap = [min(h,eligible(d,a,b,seed)) for h,(a,b) in zip(H,layers)]
        fixed = 0 if seed is None else C(p,seed[0])*C(q,s-seed[0])
        box = fixed + dot(w,cap)
        D = F(box)
        dual = []
        primal = None
        if layers and (verbose or box > B):
            if rows is None:
                rows = []
                for i in range(p+1):
                    for j in range(q+1):
                        if i+j == 0:
                            continue  # Never use the instance being bounded.
                        for u in range(min(i,s)+1):
                            for v in range(min(j,s-u)+1):
                                row = [C(p-i,a-u)*C(q-j,b-v) for a,b in layers]
                                if any(row):
                                    sub = (n-i-j,p-i+2*u,q-j+2*v)
                                    assert sub[0] < n
                                    rows.append(((i,j,u,v),row,rhs(*sub)))
            A = [row for tag,row,h in rows]
            h = []
            for (i,j,u,v),row,y in rows:
                spent = 0 if seed is None else C(p-i,seed[0]-u)*C(q-j,s-seed[0]-v)
                h.append(y-spent)
            assert min(h) >= 0
            res = linprog(-np.array(w,dtype=float), A_ub=A, b_ub=h,
                          bounds=list(zip([0]*len(cap),cap)), method="highs-ds")
            assert res.success, res.message
            # Reconstruct a dual, then cover any exact coefficient deficit
            # by its box row. No exclusion depends on solver tolerances.
            cover = [F(0)]*len(w)
            D = F(fixed)
            for k, z in enumerate(res.ineqlin.marginals):
                y = max(F(0), F(float(-z)).limit_denominator(10**7))
                if y:
                    dual.append([rows[k][0],str(y)])
                    D += y*h[k]
                    for l, coeff in enumerate(A[k]):
                        cover[l] += y*coeff
            D += sum(max(F(0),wi-ci)*hi for wi,ci,hi in zip(w,cover,cap))
            if D > box:
                D, dual = F(box), []
            if verbose:
                x = [max(F(0), F(float(v)).limit_denominator(10**7)) for v in res.x]
                def feasible(x):
                    return (all(0 <= z <= c for z,c in zip(x,cap))
                            and all(dot(row,x) <= y for row,y in zip(A,h)))
                if feasible(x):
                    primal = fixed + dot(w,x)
                print(mode, "seed",seed,"box",box,"LP primal",primal,
                      "verified dual",D,"B",B,flush=True)
                if mode == "product-floor stress test" and D >= B+1:
                    xi = [int(z) for z in x]
                    if not (feasible(xi) and fixed+dot(w,xi)>B):
                        ans = milp(np.zeros(len(w)), integrality=np.ones(len(w)),
                                   bounds=Bounds(np.zeros(len(w)),cap),
                                   constraints=LinearConstraint(A+[[-v for v in w]],
                                       -np.inf,h+[fixed-B-1]),
                                   options={"time_limit":12})
                        if ans.x is not None:
                            xi = [int(round(z)) for z in ans.x]
                    if feasible(xi) and fixed+dot(w,xi)>B:
                        print("INTEGER SLICE-FEASIBLE COUNTS, NOT A FAMILY:",
                              "seed",seed,"weight",fixed+dot(w,xi),
                              list(zip(layers,xi)),flush=True)
        if mode == "certified":
            state.append({"seed":seed,"cap":cap,"fixed":fixed,"dual":dual,"upper":str(D)})
        best = max(best,D.numerator//D.denominator)
    if mode == "certified":
        certs[str((n,p,q))] = {"B":B,"layers":layers,"branches":state,"upper":best}
    return best

B = product(*target)
assert B == 1260872
U = upper(*target)
out = Path(tempfile.mkdtemp(prefix="slice17-"))/"certificates.json.gz"
with gzip.open(out,"wt",encoding="ascii") as f:
    json.dump(certs,f,separators=(",",":"))
print("INDEPENDENT RESULT",target,"B",B,"upper",U,
      "states",len(certs),"dual archive",str(out),flush=True)
if U > B:
    # Products are LOWER bounds on the unknown slice maxima. Feasibility
    # even with these smaller RHS values proves that the true cuts allow
    # those counts. Infeasibility in this diagnostic proves no exclusion.
    branches(*target,product,"product-floor stress test")
```
