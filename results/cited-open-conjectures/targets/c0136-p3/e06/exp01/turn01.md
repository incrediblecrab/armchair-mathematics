```python
from functools import cache
from itertools import groupby
from math import comb, factorial, prod
from collections import Counter
import shutil, time

def v5(x):
    assert x > 0
    k = 0
    while x % 5 == 0:
        x //= 5
        k += 1
    return k

df = [prod(range(1, 2*d+2, 2)) for d in range(65)]
vd = [v5(x) for x in df]
vf = [v5(factorial(h)) for h in range(22)]

# Unbounded-part knapsack: maximum possible E-q at an admissible length.
dp = {(0, 0): 0}
for w in range(1, 61):
    for W in range(w, 61):
        for n in range(1, W+1):
            prev = dp.get((W-w, n-1))
            if prev is not None:
                dp[W, n] = max(dp.get((W, n), -1), prev + vd[w+1])
ks = {}
for h in range(2, 22):
    W = 3*h-3
    ks[h] = max(vf[h]+dp[W,n]-h//2 for n in range(1, W+1)
                if (2*h+n-1) % 5 == 0)
K = max(ks.values()) + 1  # extra digit distinguishes equality from strict inequality
M = 5**K
half = (M+1)//2
print("max(E-q) by genus:", ks, "shared precision:", K, flush=True)
print("available accelerators:", {x: shutil.which(x) for x in ("c++","g++","clang++")}, flush=True)

def groups(t):
    return [(v, len(tuple(run))) for v,run in groupby(t)]

def biparts(r):
    gs = groups(r)
    def visit(i, l, rr, w, c):
        if i == len(gs):
            yield l, rr, w, c
            return
        d, m = gs[i]
        for j in range(m+1):
            yield from visit(i+1, l+(d,)*j, rr+(d,)*(m-j),
                             w+(d-1)*j, c*comb(m,j))
    return visit(0, (), (), 0, 1)

@cache
def N(g, t):
    n = len(t)
    if n == 1:
        assert g >= 1 and t == (3*g-2,)
        return df[t[0]] % M
    if g == 0:
        return (factorial(n-3)*prod(df[d] for d in t)
                // prod(factorial(d) for d in t)) % M
    d, r = t[0], t[1:]
    if d == 1:
        return 3*(2*g+n-3)*N(g,r) % M
    val = 0
    for j,m in groups(r):
        if d+j == 0:
            continue
        i = r.index(j)
        child = tuple(sorted(r[:i]+r[i+1:]+(d+j-1,)))
        val += m*(2*j+1)*N(g,child)
    if d >= 2:
        for a in range(d//2):
            b = d-2-a
            val += (1 if a == b else 2)*12*g*N(g-1,tuple(sorted((a,b)+r)))
        for l,rr,w,c in biparts(r):
            for a in range((-w-2)%3, d-1, 3):
                b = d-2-a
                g1 = (a+w+2)//3
                val += (half*c*comb(g,g1)
                        *N(g1,tuple(sorted((a,)+l)))
                        *N(g-g1,tuple(sorted((b,)+rr))))
    return val % M

def parts(w, lo=1):
    if not w:
        yield ()
    for i in range(lo, w+1):
        for tail in parts(w-i,i):
            yield (i+1,)+tail

# Independently check the two supplied exact integrals against the recurrence.
for h,d,num,den in [(10,23,1397337221,594406696550400000),
                    (11,26,1371572659,57063042868838400000)]:
    t = (2,)*5+(d,)
    scaled, rem = divmod(24**h*factorial(h)*prod(df[j] for j in t)*num, den)
    assert rem == 0 and N(h,t) == scaled % M

start = time.monotonic()
for h in range(2,13):
    q = h//2
    hist = Counter()
    for t in parts(3*h-3):
        if h >= 12 and (2*h+len(t)-1)%5:
            continue
        E = vf[h]+sum(vd[j] for j in t)
        z = N(h,t)
        if z:
            e = max(0,E-v5(z))
        else:
            assert E < K
            e = 0
        hist[e] += 1
        if e > q:
            print("EXCESS",h,t,E,z,flush=True)
            raise SystemExit
    print("genus",h,"scope",("all" if h<12 else "minimal-mark lengths"),
          "count",sum(hist.values()),"denominator exponent histogram",sorted(hist.items()),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```


