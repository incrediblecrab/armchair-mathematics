```python
from math import comb
from time import monotonic
from itertools import groupby
import sympy as sp

R = 121
# Every maximal chain has a distinct word of r edge labels. By Thm. 4.9,
# H(1) <= 2^r * (number of maximal chains), and all coefficients are >= 0.
width = (R * (1 + (2*R+1).bit_length()) + 8)//8
K = 8*width
X = 1 << K
B, T, U = {}, {}, {}  # bridges/triangles; theta with/without direct edge
B[0, 0] = T[0, 0] = 1

def solve(r, buckets):
    # buckets[q] = sum over nonempty flats with contraction rank q of H(M/F)(X)
    v = (X-1) << (K*r)
    if r & 1:
        v = -v
    for q, h in enumerate(buckets):
        if h:
            d = r-q
            w = (h << (K*(d+1))) - h
            v += w if d & 1 else -w
    res, rem = divmod(v, X-1)
    assert rem == 0 and res > 0
    return res

def build(a, b):
    u = a + 2*b
    db, sep, omit = ([0]*(u+1) for _ in range(3))
    for j in range(b+1):
        m = b-j
        # Coefficients of s^i t^j in the identified/separate path enumerators
        # (1+s)^a(1+3s+t)^b and (2+s)^a(3+3s+t)^b, respectively.
        f = comb(b, j)
        g = (f * 3**m) << a
        fprev = gprev = 0
        for i in range(a+m+1):
            if (i, j) != (a, b):
                q = i+2*j
                w = f*B[i, j]
                db[q] += w
                sep[q+1] += g*T[i, j]
                if i == a+m:
                    # No path was fully contracted in the identified case;
                    # no direct edge was created in the separate case.
                    assert f == g
                    omit[q] += w
                    omit[q+1] += g*(T[i, j]-U[i, j])
            if i < a+m:
                l = a+m-i+1
                fprev, f = f, ((a+3*m-4*i)*f + 3*l*fprev)//(i+1)
                gprev, g = g, ((a+2*m-3*i)*g + l*gprev)//(2*(i+1))
    v = B[a, b] = solve(u, db)
    db[u] = omit[u] + v if False else v
    omit[u] += v
    common = [d+s for d, s in zip(db, sep)]
    T[a, b] = solve(u+1, common)
    U[a, b] = solve(u+1, [c-o for c, o in zip(common, omit)])
    raw = U[a, b].to_bytes(width*(u+1), 'little')
    h = [int.from_bytes(raw[k:k+width], 'little') for k in range(0,len(raw),width)]
    assert h[0] == 2**a*3**b-2**b and h == h[::-1]
    return h

def gamma(h):
    n = len(h)-1
    rem = h.copy()
    g = []
    for i in range(n//2+1):
        v = rem[i]
        g.append(v)
        for j in range(n-2*i+1):
            rem[i+j] -= v*comb(n-2*i,j)
    assert not any(rem)
    return g

# A point (p,k) denotes z=-p/2^k; None denotes -infinity.
def sign(g, point):
    if point is None:
        return (-1)**(len(g)-1)
    p, k = point
    if not p:
        return 1
    v = g[-1]
    shift = 0
    for c in g[-2::-1]:
        shift += k
        v = (c << shift) - p*v
    return (v > 0) - (v < 0)

def grid(r, refinement):
    yield (0, 0)
    for e in range(-2*r, 2*r.bit_length()+6):
        depth = max(0, ((2*r)//(1+abs(e))**2).bit_length()-1) + refinement
        s = 1 << depth
        for j in range(s):
            p, k = s+j, depth-e
            if k < 0:
                p, k = p << -k, 0
            reduce = min(k, (p & -p).bit_length()-1)
            yield (p >> reduce, k-reduce)
    yield None

def witness(g, r, prev):
    assert min(g) > 0
    if prev is not None and all(sign(g, pt) == (-1)**i for i,pt in enumerate(prev)):
        return prev
    for extra in range(3):
        data = ((sign(g,pt), pt) for pt in grid(r,extra))
        runs = []
        for sg, group in groupby((item for item in data if item[0]), key=lambda v:v[0]):
            pts = [item[1] for item in group]
            runs.append(pts[len(pts)//2])
        if len(runs) == len(g):
            runs[0] = (0, 0)
            if len(runs)>1:
                runs[-1] = None
            return runs
    return None

def search():
    t0 = monotonic()
    tested = mixed = fallbacks = 0
    for r in range(2, R+1):
        prev = None
        for b in range((r-1)//2+1):
            a = r-1-2*b
            h = build(a,b)
            g = gamma(h)
            if (a,b)==(4,0):
                assert g == [15,201,109]
                print("control", h, g, g[1]**2-4*g[0]*g[2], flush=True)
            prev = witness(g, r, prev)
            if prev is None:
                fallbacks += 1
                z = sp.Symbol('z')
                p = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ).sqf_part()
                count = p.count_roots(-sp.oo,0)
                if count < p.degree():
                    print("CANDIDATE a,b,H,G,sqfdeg,negative-count:", a,b,h,g,p.degree(),count,flush=True)
                    return
            if (a,b)==(2,2):
                print("sample a,b,H,G,alternating dyadic points:", a,b,h,g,prev, flush=True)
            tested += 1
            mixed += bool(a*b)
        if r%10 == 0:
            print("through rank",r,"tested",tested,"mixed",mixed,"seconds",round(monotonic()-t0,1),flush=True)
        if monotonic()-t0 > 210:
            break
    print("COMPLETE rank",r,"total",tested,"mixed",mixed,"Sturm fallbacks",fallbacks,flush=True)

search()
```
