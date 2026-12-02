```python
from math import comb, gcd
from itertools import accumulate
from functools import lru_cache
from time import monotonic

def box(buf, p, gap, weight):
    # Add weight * p * (1 + x + ... + x**gap) to a difference array.
    if weight:
        for i, a in enumerate(p):
            b = weight * a
            buf[i] += b
            buf[i + gap + 1] -= b

def finish(buf):
    p = list(accumulate(buf))
    assert p.pop() == 0
    return p

def negQsign(gap):
    return 1 if gap & 1 else -1

def uniform(k, n):
    H = {}
    for t in range(k + 1, n + 1):
        d = t - k
        buf = [0] * (d + 1)
        box(buf, [1], d - 1, negQsign(d))  # C_d - Q_d
        for i, p in H.items():
            box(buf, p, t - i, negQsign(t - i) * comb(t, i))
        H[t] = finish(buf)
    return H

def single_direct(n, s):
    # Literal QH=C on individual cyclic complement types.
    def rk(u, v):
        return min(4, min(u, 3) + v)
    H = {}
    for u in range(s + 1):
        for v in range(n - s + 1):
            t = u + v
            if not t:
                continue
            r = rk(u, v)
            if (u and rk(u-1, v) < r) or (v and rk(u, v-1) < r):
                continue
            d = t - r
            buf = [0] * (d + 1)
            box(buf, [1], d - 1, negQsign(d))
            for (a, b), (e, p) in H.items():
                if a <= u and b <= v:
                    g = d - e
                    assert g > 0
                    box(buf, p, g, negQsign(g) * comb(u, a) * comb(v, b))
            H[u, v] = d, finish(buf)
    return H[s, n-s][1]

def delta(n, s, U3):
    # D[t]: summed spanning-cyclic H over t-subsets, minus the uniform sum.
    # Sum QH=C over spanning t-subsets T, even noncyclic ones: the cyclic
    # subcomplements of T are precisely those in its coloop-free core,
    # whose nullity equals that of T. Nonspanning t-subsets lie in the s-set.
    D = {}
    for t in range(5, n + 1):
        d = t - 4
        c = comb(s, t)
        buf = [0] * (d + 1)
        box(buf, [1], d - 1, -c * negQsign(d))
        for i, p in D.items():
            g = t - i
            box(buf, p, g, negQsign(g) * comb(n-i, t-i))
        for i in range(4, min(s, t-1) + 1):
            # Pairs Y subset T: Y a cyclic i-subset of the s-set, T spanning.
            count = comb(s, i) * comb(n-i, t-i) - c * comb(t, i)
            g = t - i - 1
            box(buf, U3[i], g, negQsign(g) * count)
        D[t] = finish(buf)
    return D[n]

def gamma(h):
    p = h.copy()
    d = len(p) - 1
    assert p == p[::-1]
    out = []
    for i in range(d//2 + 1):
        a = p[i]
        out.append(a)
        for k in range(d - 2*i + 1):
            p[i+k] -= a * comb(d - 2*i, k)
    assert not any(p)
    return out

def sign(a):
    return (a > 0) - (a < 0)

def at_negative_dyadic(p, a, b):
    # Exact sign at -a / 2**b.
    h = p[-1]
    shift = 0
    for v in reversed(p[:-1]):
        shift += b
        h = (v << shift) - a*h
    return sign(h)

def common_cuts(P, R, n):
    d = len(P) - 1
    assert min(P[0], R[0], P[-1], R[-1]) > 0
    @lru_cache(None)
    def common(a, b):
        v = at_negative_dyadic(P, a, b)
        return v if v and v == at_negative_dyadic(R, a, b) else 0
    for bits in range(8):
        cuts = [(0, 0)]
        last = 1
        for e in range(-n-4, 2*n.bit_length()+3):
            for k in range(1 << bits):
                a = ((1 << bits) + k) << max(0, e)
                b = bits + max(0, -e)
                trim = min(b, (a & -a).bit_length()-1)
                a, b = a >> trim, b-trim
                v = common(a, b)
                if v == -last:
                    cuts.append((a, b))
                    last = v
            if len(cuts) == d+1:
                return bits, cuts
    return None, cuts

def sturm(p):
    def variations(s):
        return sum(a != b for a,b in zip(s, s[1:]))
    A = p[:]
    B = [i*p[i] for i in range(1, len(p))]
    seq = [A, B]
    while len(B) > 1:
        R = A[:]
        L = abs(B[-1])
        while len(R) >= len(B):
            off = len(R) - len(B)
            v = R[-1] * sign(B[-1])
            R = [a * L for a in R]
            for i, a in enumerate(B):
                R[off+i] -= v*a
            while R and not R[-1]:
                R.pop()
        if not R:
            break
        g = gcd(*R)
        R = [-(a//g) for a in R]
        seq.append(R)
        A, B = B, R
    left = [sign(f[-1]) * (-1)**(len(f)-1) for f in seq]
    right = [next(sign(a)*(-1)**i for i,a in enumerate(f) if a) for f in seq]
    return len(seq[-1])-1, variations(left), variations(right)

for q in (5, 7, 9):
    start = monotonic()
    m = q*q + 1
    n = 2*m
    U = uniform(4, n)[n]
    U3 = uniform(3, m)
    ds = {s: delta(n, s, U3) for s in (m, q+1, 4)}
    if q == 5:
        for s in (m, q+1, 4):
            assert single_direct(n, s) == [a+b for a,b in zip(U, ds[s])]
        print("q=5: independent literal complement-type inversions match all three corrections", flush=True)
    H0 = [u+a+q*m*b for u,a,b in zip(U,ds[m],ds[q+1])]
    step = [m*m//4 * x for x in ds[4]]
    H1 = [a+(m-1)*b for a,b in zip(H0, step)]
    P, R = gamma(H0), gamma(H1)
    assert P[0] == comb(n-1,4)-comb(m,4)-q*m*comb(q+1,4)
    assert R[0] == P[0]-(m-1)*m*m//4
    bits, cuts = common_cuts(P, R, n)
    print("q,n,rank,jmax,degree:", q,n,n-4,m-1,len(P)-1,
          "endpoint constants:", P[0],R[0],
          "endpoint leading coefficients:", P[-1],R[-1],
          "common sign changes:",len(cuts)-1,"grid bits:",bits, flush=True)
    if q == 5:
        print("common cuts z=-a/2^b, ascending |z|:",cuts, flush=True)
    if bits is None:
        print("INCONCLUSIVE partition; not evidence of a counterexample", flush=True)
        break
    if q <= 7:
        print("representative j=0 Sturm (gcd degree,V(-inf),V(0-)):",sturm(P), flush=True)
    print("elapsed seconds:",round(monotonic()-start,2), flush=True)
```
