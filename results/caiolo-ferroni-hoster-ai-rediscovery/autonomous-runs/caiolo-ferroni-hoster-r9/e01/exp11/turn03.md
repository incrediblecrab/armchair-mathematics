```python
from math import comb
from time import monotonic
import sympy as sp

R = 121
# Pack H into a single integer H(X). By Thm. 4.9, H(1) <= 2^R (2R)^R:
# a maximal chain is determined by its word of at most R distinct edge labels.
width = (R * (1 + (2*R).bit_length()) + 8) // 8
bits = 8 * width
X = 1 << bits
B = {(0, 0): 1}  # direct sum of bridges and triangles
T = {(0, 0): 1}  # theta with a direct pole edge
U = {}           # theta without a direct pole edge

def solve(r, counts):
    v = (-1)**r * ((X-1) << (bits*r))
    for q, h in enumerate(counts):
        if h:
            d = r-q
            assert d > 0
            w = (h << (bits*(d+1))) - h
            v += w if d % 2 else -w
    val, rem = divmod(v, X-1)
    assert rem == 0 and val > 0
    return val

def build(a, b):
    u = a + 2*b
    joined, apart, remove = ([0]*(u+1) for _ in range(3))
    for j in range(b+1):
        m = b-j
        # Coefficients in s, for fixed t^j, in
        # (1+s)^a(1+3s+t)^b and (2+s)^a(3+3s+t)^b.
        f = comb(b, j)
        g = f * 3**m * 2**a
        f0 = g0 = 0
        for i in range(a+m+1):
            if (i,j) != (a,b):
                q = i+2*j
                w = f*B[i,j]
                joined[q] += w
                apart[q+1] += g*T[i,j]
                if i == a+m:
                    assert f == g
                    remove[q] += w
                    remove[q+1] += g*(T[i,j]-U[i,j])
            if i < a+m:
                l = a+m+1-i
                f0, f = f, ((a+3*m-4*i)*f + 3*l*f0)//(i+1)
                g0, g = g, ((a+2*m-3*i)*g + l*g0)//(2*(i+1))
    v = B[a,b] = solve(u, joined)
    joined[u] = v
    remove[u] += v
    all_flats = [a+b for a,b in zip(joined,apart)]
    T[a,b] = solve(u+1, all_flats)
    U[a,b] = solve(u+1, [v-w for v,w in zip(all_flats,remove)])
    raw = U[a,b].to_bytes(width*(u+1), "little")
    h = [int.from_bytes(raw[i:i+width], "little") for i in range(0,len(raw),width)]
    assert h[0] == 2**a*3**b - 2**b and h == h[::-1]
    return h

def gamma(h):
    d = len(h)-1
    g = []
    rem = h.copy()
    for i in range(d//2+1):
        v = rem[i]
        g.append(v)
        for j in range(d-2*i+1):
            rem[i+j] -= v*comb(d-2*i,j)
    assert not any(rem)
    return g

# Exact signs at z=-p/2^k, with None standing for minus infinity.
def sign(g, pt):
    if pt is None:
        return (-1)**(len(g)-1)
    p,k = pt
    v = g[-1]
    shift = 0
    for c in reversed(g[:-1]):
        shift += k
        v = (c << shift) - p*v
    return (v>0)-(v<0)

def grid(r, extra):
    yield (0,0)
    for e in range(-2*r, 2*r.bit_length()+6):
        depth = max(0, (2*r//(1+abs(e))**2).bit_length()-1)+extra
        for j in range(1 << depth):
            p, k = (1 << depth)+j, depth-e
            if k < 0:
                p,k = p << -k,0
            common = min(k,(p & -p).bit_length()-1)
            yield (p >> common,k-common)
    yield None

def witness(g,r,prior):
    if min(g) <= 0:
        return None
    if prior and all(sign(g,p) == (-1)**i for i,p in enumerate(prior)):
        return prior
    for extra in range(3):
        prev = 0
        runs = []
        for p in grid(r,extra):
            s = sign(g,p)
            if s:
                if s != prev:
                    runs.append([])
                    prev = s
                runs[-1].append(p)
        if len(runs) == len(g):
            pts = [v[len(v)//2] for v in runs]
            pts[0] = (0,0)
            if len(pts)>1:
                pts[-1] = None
            return pts
    return None

def sturm(coeff):
    z = sp.Symbol("z")
    p = sp.Poly.from_list(coeff[::-1], z, domain=sp.ZZ).sqf_part()
    return (p.degree(), int(p.count_roots(-sp.oo,0)))

def search():
    t0 = monotonic()
    tested = mixed = fallbacks = 0
    for r in range(2,R+1):
        prior = None
        for b in range((r-1)//2+1):
            a = r-1-2*b
            h = build(a,b)
            g = gamma(h)
            if (a,b)==(4,0):
                assert g == [15,201,109]
                print("control", h,g,g[1]**2-4*g[0]*g[2],flush=True)
            prior = witness(g,r,prior)
            if prior is None:
                fallbacks += 1
                cert = sturm(h)
                if cert[0] != cert[1]:
                    print("CANDIDATE a,b,H,G,H(sqfdeg,negative_count)",
                          a,b,h,g,cert,flush=True)
                    return
            if (a,b)==(2,2):
                print("mixed a,b,H,G,H(sqfdeg,negative_count)",
                      a,b,h,g,sturm(h),flush=True)
            tested += 1
            mixed += bool(a*b)
        if r % 10 == 0:
            print("rank",r,"tested",tested,"mixed",mixed,
                  "seconds",round(monotonic()-t0,1),flush=True)
        if monotonic()-t0 > 210:
            break
    print("COMPLETE rank",r,"tested",tested,"mixed",mixed,
          "exact Sturm fallbacks",fallbacks,flush=True)

search()
```
