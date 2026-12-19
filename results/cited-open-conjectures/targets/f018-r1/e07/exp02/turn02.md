```python
from math import comb, factorial, gcd, prod
from functools import lru_cache
import sympy as sp

a, b, c, d, e = steps = tuple(256**i for i in range(5))
origin = 96 * sum(steps)
p02 = (-b-c, -b, a-c)
p24 = (-b, c-b)
p26 = tuple(x+d-a for x in p02) + tuple(x+e-a for x in p24)
p05 = (a-d, e-d)
p35 = (-a-c, b-c, -d, e-a-d)

# P_h(u) = h! Q_h(7+u), encoded in base B, one digit per coefficient.
# All input polynomial coefficients are nonnegative for h <= 6.
S = 256
B = 1 << S
mask = B-1
U = sp.Symbol("u")
fall = [prod(B+7-j for j in range(q)) for q in range(7)]
guards = [sum((B//2) << (S*i) for i in range(2*h+1)) for h in range(6)]

def add(out, src, shifts):
    for shift in shifts:
        for x, val in src.items():
            y = x+shift
            out[y] = out.get(y, 0)+val

def mul(src, shifts):
    out = {}
    add(out, src, shifts)
    return out

def digits(p, deg):
    return [(p >> (S*i)) & mask for i in range(deg+1)]

def ev(co, t):
    z = 0
    for v in reversed(co):
        z = z*t+v
    return z

@lru_cache(maxsize=16384)
def isolate(co):
    poly = sp.Poly.from_list(list(reversed(co)), gens=U, domain=sp.ZZ)
    intervals = poly.intervals(inf=0, eps=sp.Rational(1, 3))
    # Every sign cell on [0,infinity) containing an integer is sampled,
    # including the unbounded cell and integer roots themselves.
    tests = {0, 1}
    for (lo, hi), mult in intervals:
        tests.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    bad = next((t for t in sorted(tests) if ev(co, t) < 0), None)
    return bad, len(intervals)

def check(h, j, x, L, M, R, stats, r, v, m):
    # For 07 the factorial normalizations give (h+1)M²-hLR.
    n = M*M
    den = L*R
    if j == 6:
        n *= h+1
        den *= h
    g = guards[h]
    stats[0] += 1
    # Guard bits compare polynomial coefficients simultaneously; the mass
    # bound below makes borrow between digits impossible.
    if ((g+n-(3 if j == 3 else 2)*den) & g) != g:
        stats[1] += 1
    if ((g+n-den) & g) == g:
        stats[2] += (n == den)
        return
    stats[3] += 1
    co = [u-w for u,w in zip(digits(n, 2*h), digits(den, 2*h))]
    common = gcd(*co)
    t, roots = isolate(tuple(z//common for z in co))
    stats[4] += bool(roots)
    if t is not None:
        k = 7+t
        xyz = [(x//s) % 256 - 96 for s in steps]
        xyz[4] -= r+v+k
        hs = (h,h,h) if j == 3 else (h+1,h,h-1)
        vals = tuple(ev(digits(p, hh), t)//factorial(hh)
                     for p, hh in zip((L,M,R), hs))
        l, mid, rr = vals
        assert mid*mid < l*rr
        print("FAIL (r,v,m,k), direction, h, Laurent center, LMR, determinant:",
              (r,v,m,k), j, h, tuple(xyz)+(r+k-h,), vals, mid*mid-l*rr,
              flush=True)
        raise SystemExit

def run(r, v, m):
    mass_bound = factorial(6)*4**m*8**r*11**v*3**8
    assert 18*mass_bound**2 < B//2
    base = {origin: 1}
    for _ in range(m):
        base = mul(base, p35)
    seed = [base]
    for marked in [False]*r + [True]*v:
        nxt = [{} for _ in range(len(seed)+1)]
        linear = p02 + (tuple(x+e for x in p02) if marked else ())
        for i, row in enumerate(seed):
            add(nxt[i], row, p26)
            add(nxt[i+1], row, linear)
        seed = nxt

    active, hist = [], []
    results = {}
    for h in range(7):
        active = [mul(row, p05) for row in active]
        if h < len(seed):
            active.append(seed[h])
        P = {}
        for i, row in enumerate(active):
            q = h-i
            weight = fall[q]*(factorial(h)//factorial(q))
            for x, val in row.items():
                P[x] = P.get(x, 0)+val*weight

        whole = digits(sum(P.values()), h)
        for t in (0,1):
            k = 7+t
            expected = sum(comb(r,i)*3**i*5**(r-i) *
                           comb(v,j)*6**j*5**(v-j) *
                           comb(k,h-i-j)*2**(h-i-j)
                           for i in range(r+1) for j in range(v+1)
                           if 0 <= h-i-j <= k)
            assert ev(whole,t) == factorial(h)*4**m*expected
        if h <= 5:
            st = results[h,3] = [0]*5
            for x,L in P.items():
                R = P.get(x+2*c)
                if R is not None:
                    check(h,3,x+c,L,P.get(x+c,0),R,st,r,v,m)
        if h >= 2:
            high, mid = hist
            st = results[h-1,6] = [0]*5
            for x,R in high.items():
                L = P.get(x)
                if L is not None:
                    check(h-1,6,x,L,mid.get(x,0),R,st,r,v,m)
        hist = (hist+[P])[-2:]

    print((r,v,m), "k>=7; columns: h, direction, positive-endpoint triples,",
          "not certified at stronger ratio (3 for 14; 2 for 07), identically zero D,",
          "root-isolation cases, cases with nonnegative real root", flush=True)
    for (h,j), stats in sorted(results.items()):
        print(h, j, *stats, flush=True)

for params in ((1,2,24),(3,0,24),(1,2,30),(3,0,30)):
    run(*params)
```
