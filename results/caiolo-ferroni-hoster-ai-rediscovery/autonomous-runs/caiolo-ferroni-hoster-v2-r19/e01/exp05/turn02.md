```python
from itertools import product
from math import comb, prod

def model(states, rank, ext):
    states = sorted(states, key=rank)
    r = list(map(rank, states))
    Z = [[int(i == j) if r[i] >= r[j] else ext(u, v)
          for j, v in enumerate(states)] for i, u in enumerate(states)]
    return r, Z

def U(d, n):
    return model(range(d+1), int, lambda i, j: 1 if j == d else comb(n-i, j-i))

def plane(q):
    return model(range(4), int, lambda i, j:
                 1 if j == 3 else q+1 if i == 1 else q*q+q+1)

def direct(P, Q):
    r, Z = P
    s, W = Q
    return model(product(range(len(r)), range(len(s))),
                 lambda u: r[u[0]] + s[u[1]],
                 lambda u, v: Z[u[0]][v[0]] * W[u[1]][v[1]])

def tr(k, P):
    r, Z = P
    return model([i for i in range(len(r)) if r[i] < k] + [None],
                 lambda i: k if i is None else r[i],
                 lambda i, j: 1 if j is None else Z[i][j])

def nested(a, b, c):
    return tr(7, direct(tr(4, direct(U(2, a), U(3, b))), U(4, c)))

def two4(a, b):
    return tr(7, direct(U(4, a), U(4, b)))

def mixed(q, n):
    return tr(7, direct(direct(plane(q), plane(q)), tr(3, direct(U(2, n), U(2, n)))))

def lines(n, b):
    states = [(i, j) for j in range(4) for i in range(7-2*j) if i+j <= b]
    def ext(u, v):
        if v is None:
            return 1
        i, j = u
        s, t = v
        unused = b-i-j
        ans = 0
        for h in range(i+1):
            f, p = t-j-h, s-i+h
            if min(f, p) >= 0 and f+p <= unused:
                ans += comb(i, h)*comb(unused, f)*comb(unused-f, p)*n**p
        return ans
    return model(states+[None], lambda u: 7 if u is None else u[0]+2*u[1], ext)

# Recompute the entire interpolation grid from the defining incidence inverse,
# independently of the flag h-vector calculation in turn 1.
def gamma(P):
    r, Z = P
    def H(x):
        h = [0]*len(r)
        kernel = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(8)]
        for i in reversed(range(len(r))):
            h[i] = (-x)**(7-r[i]) - sum(
                Z[i][j]*kernel[r[j]-r[i]]*h[j]
                for j in range(i+1, len(r)) if Z[i][j])
        return h[0]
    a, d = H(0), -H(-1)
    u, rem = divmod(H(1)-64*a-d, 4)
    assert rem == 0
    b, rem = divmod(H(2)-729*a-8*d-36*u, 18)
    assert rem == 0
    c = u-4*b
    assert H(-2) == a-2*b+4*c-8*d
    return a, b, c, d

def disc(g):
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def indices(deg):
    return list(product(*(range(d+1) for d in deg)))

def newton(deg, fn):
    grid = indices(deg)
    A = {k: fn(k) for k in grid}
    for i, d in enumerate(deg):
        for order in range(1, d+1):
            for k in reversed(grid):
                if k[i] >= order:
                    p = k[:i] + (k[i]-1,) + k[i+1:]
                    A[k] = tuple(x-y for x, y in zip(A[k], A[p]))
    return A

def evaluate(A, k):
    out = [0]*4
    for j, g in A.items():
        w = prod(comb(x, y) for x, y in zip(k, j))
        for i in range(4):
            out[i] += w*g[i]
    return tuple(out)

def signstats(vals):
    v = list(vals)
    return (sum(x < 0 for x in v), sum(x == 0 for x in v),
            sum(x > 0 for x in v), min(v), min((x for x in v if x > 0), default=None))

def test(name, build, base, deg):
    A = newton(deg, lambda k: gamma(build(*(x+y for x, y in zip(base, k)))))
    zero = (0,)*len(base)
    print(name, "base gamma:", A[zero], flush=True)
    # Seek the shorter certificate of three common disjoint root intervals.
    V = [(a, 100*b+ d-1000*a-10*c, a-b+c-d, d) for a,b,c,d in A.values()]
    print("  Newton sign stats (#negative,#zero,#positive,min,min-positive)")
    for j, label in enumerate(("G(0)", "-1000G(-1/10)", "G(-1)", "leading")):
        print("   ", label, signstats(v[j] for v in V))
    print("  base values in that order:", V[0])
    dd = tuple(4*d for d in deg)
    def Dtable(offset):
        return newton(dd, lambda k: (disc(evaluate(A, tuple(x+y for x,y in zip(k, offset)))),))
    DN = Dtable(zero)
    stats = signstats(x for x, in DN.values())
    print("  full discriminant, binomial basis:", stats, "constant", DN[zero][0], flush=True)
    if stats[0] == 0:
        assert DN[zero][0] > 0
        return
    if name == "lines(n,b)":
        # Separate the few small integral block counts from the infinite tail.
        for shift in range(1, 21):
            D = Dtable((0, shift))
            s = signstats(x for x, in D.values())
            if s[0] or D[zero][0] <= 0:
                continue
            print("  strictly positive tail b >=", base[1]+shift, "stats", s)
            for j in range(shift):
                Dj = newton((dd[0],), lambda k: (disc(evaluate(A, (k[0],j))),))
                s = signstats(x for x, in Dj.values())
                print("  fixed b =", base[1]+j, "stats", s, "constant", Dj[(0,)][0])
                if s[0]:
                    import sympy as sp
                    x = sp.Symbol("x")
                    poly = sp.Poly(sum(v*sp.prod(x-i for i in range(k))/sp.factorial(k)
                                       for (k,), (v,) in Dj.items()), x)
                    print("   nonnegative root intervals:", poly.intervals(inf=0, eps=sp.Rational(1,8)))
            return

test("nested", nested, (3,4,5), (1,2,3))
test("two4", two4, (4,4), (3,3))
test("lines(n,b)", lines, (2,4), (6,6))
test("mixed", mixed, (2,2), (6,2))
```
