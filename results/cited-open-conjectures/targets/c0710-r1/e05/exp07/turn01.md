```python
from math import gcd, isqrt
from itertools import accumulate
import sys
sys.set_int_max_str_digits(0)

def square(z):
    return z >= 0 and isqrt(z)**2 == z

def b(m):
    j = m // 2
    return j * (3*j + (1 if m % 2 else -1)) // 2

targets = [(m, b(m)) for m in range(13, 21)]
for m, N in targets:
    assert sum(square(1 + 24*n) for n in range(N)) == m-1
    assert square(1 + 24*N)
print("targets (required count, length):", targets, flush=True)

# Integer division polynomials W[n] evaluated at the seed.
# X(nP) = x - W[n-1]*W[n+1]/W[n]^2.
def slopes(h, i, j, x, y):
    K = h*i*j
    e, f, g = K//h, K//i, K//j
    assert y*y == (x+e)*(x+f)*(x+g)
    A, B, C = e+f+g, e*f+f*g+g*e, e*f*g
    b2, b4, b6, b8 = 4*A, 2*B, 4*C, 4*A*C-B*B
    W = [0, 1, 2*y,
         3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8,
         2*y*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3
              +10*b8*x*x+(b2*b8-b4*b6)*x+b4*b8-b6*b6)]
    for n in range(5, 65):
        t = n//2
        if n % 2:
            z = W[t+2]*W[t]**3 - W[t-1]*W[t+1]**3
        else:
            z, rem = divmod(W[t]*(W[t+2]*W[t-1]**2
                                  - W[t-2]*W[t+1]**2), W[2])
            assert rem == 0
        W.append(z)
    for k in range(1, 64, 2):
        if not W[k]:
            yield k, None
        else:
            den = W[k]**2
            u, v = x*den-W[k-1]*W[k+1], K*den
            c = gcd(u, v)
            yield k, (u//c, v//c)

mods = [64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
        47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
        107, 109, 113, 127, 131, 137, 139, 149, 151]
qr = {p: {r*r % p for r in range(p)} for p in mods}
mask = (0, 2, 3, 10, 13, 17, 22, 33, 35, 36, 44, 48, 54)
seeds = [(1,2,4,0,8), (1,3,7,0,21), (2,3,10,0,60),
         (2,22,35,36960,1540*4669)]
L = targets[-1][1]
for h, i, j, x, y in seeds:
    windows, wins = [0]*8, [0]*8
    zero, infinity, used, dilations = [], [], 0, 0
    mask_skip, mask_test, mask_hit, mod17_exceptions = [], [], [], []
    seen = set()
    for k, uv in slopes(h, i, j, x, y):
        if uv is None:
            infinity.append(k)
            continue
        u, v = uv
        if not u:
            zero.append(k)
            continue
        used += 1
        seen.add(uv)
        V, U = v*v, u*v
        anchors = (0,h,i,j)
        assert all(square(V + t*U) for t in anchors)
        if (h,i,j) == (2,3,10):
            excluded = k % 10 in (3,5,7)
            if excluded and (V+13*U) % 17 not in qr[17]:
                mask_skip.append(k)
            else:
                if excluded:
                    mod17_exceptions.append(k)
                mask_test.append(k)
                if all(square(V+t*U) for t in mask):
                    mask_hit.append(k)

        # n/d in lowest terms gives the same square test after
        # removing gcd(n,d)^2. Cache only exactly classified entries.
        known = {(t,1): True for t in anchors}
        for d in range(1, (L-1)//j + 1):
            dilations += 1
            base, step = d*d*V, d*U
            lo, hi = d*j-L+1, L-1
            cand = list(range(lo, hi+1))
            for p in mods:
                delta = step % p
                if delta:
                    start = base % p
                    accept = [(start+r*delta) % p in qr[p] for r in range(p)]
                    cand = [n for n in cand if accept[n % p]]
                    if len(cand) == 4:
                        break
            hits = set()
            for n in cand:
                c = gcd(n,d)
                t, e = n//c, d//c
                key = (t,e)
                if key not in known:
                    known[key] = square(e*e*V + t*e*U)
                if known[key]:
                    hits.add(n)
            assert all(d*t in hits for t in anchors)
            pref = [0, *accumulate(int(n in hits) for n in range(lo, hi+1))]
            for z, (m,N) in enumerate(targets):
                for s in range(d*j-N+1, 1):
                    windows[z] += 1
                    count = pref[s+N-lo] - pref[s-lo]
                    if count >= m:
                        wins[z] += 1
                        if wins[z] == 1:
                            a = base+s*step
                            roots = [(n,isqrt(a+n*step)) for n in range(N)
                                     if square(a+n*step)]
                            assert len(roots) == count
                            print("WIN", (h,i,j), "k,d,s", (k,d,s),
                                  "N,q,a", (N,step,a), "index,root", roots,
                                  flush=True)
    print("anchors", (0,h,i,j), "nonzero multiples", used,
          "distinct slopes", len(seen), "zero", zero, "infinity", infinity,
          "slope/dilations", dilations, "windows by target", windows,
          "wins by target", wins, flush=True)
    if (h,i,j) == (2,3,10):
        print("separate mask pass: rejected mod 17", mask_skip,
              "exceptions to predicted rejection", mod17_exceptions,
              "tested directly", mask_test, "full-mask hits", mask_hit,
              flush=True)
```
