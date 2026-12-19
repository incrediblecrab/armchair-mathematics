```python
from math import gcd, isqrt
from fractions import Fraction as F
from collections import Counter
import sys
sys.set_int_max_str_digits(0)

# Generate large slopes without guessing their numerators or denominators.
# Write s=q/a. For anchors (0,d,e,54), put
#   x=c(1+e*s), c=54*d/g^2, A=d*(54-e)/g^2, B=54*(e-d)/g^2.
# Then x, x-A, x+B are respectively c*(1+e*s),
# (d*e/g^2)*(1+54*s), (54*e/g^2)*(1+d*s).
# Their product is square at an anchored slope, giving E: y^2=x(x-A)(x+B).
# Starting at P0 (s=0), test P0 +/- 2nR; verify every anchor by isqrt.
H = 1 << 20
K = 12

def neg(P):
    return None if P is None else (P[0], -P[1])

def add(P, Q, A, B):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    z, w = Q
    if x == z:
        if y == -w:
            return None
        m = (3*x*x + 2*(B-A)*x - A*B)/(2*y)
    else:
        m = (w-y)/(z-x)
    h = m*m - (B-A) - x - z
    return h, m*(x-h)-y

def small_points(A, B):
    # For reduced x=i/j^2, any prime outside A*B occurs to even
    # order in i: it divides neither i-A*j^2 nor i+B*j^2.
    sf = [1]
    t = A*B
    p = 2
    while p*p <= t:
        if t % p == 0:
            sf += [p*k for k in sf]
            while t % p == 0:
                t //= p
        p += 1
    if t > 1:
        sf += [t*k for k in sf]
    pos = sorted(k*r*r for k in sf for r in range(1, isqrt(H//k)+1))
    yield F(0), F(0)
    for j in range(1, isqrt(H)+1):
        jj = j*j
        for n in pos:
            if gcd(n,j) != 1:
                continue
            for i in (n,-n):
                prod = i*(i-A*jj)*(i+B*jj)
                if prod < 0:
                    continue
                y = isqrt(prod)
                if y*y == prod:
                    yield F(i,jj), F(y,j*jj)

for A,B,families in [
    (1,2808,[(1,53,1)]),
    (1,675, [(2,52,2)]),
    (2,2754,[(1,52,1),(2,53,1)])
]:
    reps = {}
    seeds = 0
    for R in small_points(A,B):
        seeds += 1
        D = add(R,R,A,B)
        if D is not None:
            reps.setdefault(D[0], D)
    print("curve (A,B)", (A,B), "affine seeds up to sign", seeds,
          "distinct nonidentity doubles up to sign", len(reps), flush=True)

    for d,e,g in families:
        c = 54*d//(g*g)
        P0 = F(c), F(54*d*e,g**3)
        seen = set()
        hist = Counter()
        high = Counter()
        best = None
        largest = 0
        for D in reps.values():
            T = None
            for n in range(1,K+1):
                T = add(T,D,A,B)
                if T is None:
                    break
                for V in (T,neg(T)):
                    P = add(P0,V,A,B)
                    if P is None or P[0] <= c:
                        continue
                    s = (P[0]-c)/(e*c)
                    if s in seen:
                        continue
                    seen.add(s)
                    b,h = s.denominator,s.numerator
                    # Integer progression b^2 + i*b*h. Its endpoint
                    # square divided by gcd(a,q) is exactly b+54*h.
                    a,q = b*b,b*h
                    hits = []
                    for i in range(55):
                        z = a+i*q
                        r = isqrt(z)
                        if r*r == z:
                            hits.append((i,r))
                    roots = dict(hits)
                    assert {0,d,e,54} <= roots.keys()
                    t = F(roots[d]-b, roots[54]-b)
                    u,v = t.numerator,t.denominator
                    assert d*v < 54*u and 54*u*u < d*v*v
                    X = d*v*v-54*u*u
                    Q = 4*u*v*(v-u)*(54*u-d*v)
                    assert Q*b == h*X*X  # same progression up to square scale
                    m = len(hits)
                    hist[m] += 1
                    height = b+54*h
                    largest = max(largest,height.bit_length())
                    if height > (1<<256):
                        high[m] += 1
                    key = (-m,v,u)
                    if best is None or key < best[0]:
                        best = key,(u,v),s,[i for i,r in hits]
                    if m >= 13:
                        print("STRICT WIN", (d,e), "u,v", (u,v),
                              "a,q", (a,q), "index,root", hits, flush=True)
        print("anchors", (d,e), "distinct positive slopes by hit count",
              sorted(hist.items()), "above 2^256 by hit count", sorted(high.items()),
              "largest endpoint/gcd bit length", largest, flush=True)
        if best:
            _,uv,s,indices = best
            print("best (least denominator at maximum): u,v", uv,
                  "s=q/a", s, "indices", indices, flush=True)
```
