```python
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from sympy import primerange

def add(P, Q, a2, a4, p=None):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    red = (lambda t: t) if p is None else (lambda t: t % p)
    if x == u:
        if red(y + v) == 0:
            return None
        num, den = 3*x*x + 2*a2*x + a4, 2*y
    else:
        num, den = v-y, u-x
    m = Fraction(num, den) if p is None else num * pow(den % p, -1, p) % p
    w = red(m*m - a2 - x - u)
    return w, red(m*(x-w) - y)

def multiples(G, a2, a4, p):
    H = tuple(t % p for t in G)
    pts = [None]
    P = H
    while P is not None:
        pts.append(P)
        assert len(pts) <= p + 1 + isqrt(4*p)
        P = add(P, H, a2, a4, p)
    return pts

def slope_parts(curve, x):
    return (x, 8) if curve == 1 else (-(x+33), 12*x)

def square(t):
    return t >= 0 and isqrt(t)**2 == t

benchmark = [i for i in range(100) if square(1+24*i)]
target = len(benchmark)+1
print("benchmark", len(benchmark), benchmark, "target", target)

for curve, roots, G, seed in [
    (1, (-8,-4,-2), (0,8), (0,1,2,4)),
    (2, (0,-66,3), (-33,198), (0,1,12,24)),
]:
    r, s, t = roots
    a2, a4 = -(r+s+t), r*s+r*t+s*t
    assert G[1]**2 == (G[0]-r)*(G[0]-s)*(G[0]-t)
    P3 = add(add(G,G,a2,a4),G,a2,a4)
    num, den = slope_parts(curve, P3[0])
    lam = Fraction(num, den)
    if curve == 1:
        assert lam == Fraction(120,49)
    lo = max(seed)-99
    indices = range(lo, 100)
    control = [n for n in indices if square(lam.denominator+n*lam.numerator)]
    assert set(seed) <= set(control) and square(lam.denominator)
    print("\ncurve", curve, "3G slope", lam, "control union hits", control)

    primes = [int(p) for p in primerange(5, 4001)
              if len({v % p for v in roots}) == 3]
    tables = {p: multiples(G,a2,a4,p) for p in primes if p <= 251}
    orders = {p: len(pts) for p,pts in tables.items()}
    for p, pts in tables.items():
        num, den = slope_parts(curve, pts[1][0])
        assert num % p == 0 and den % p != 0
    print("order table (p:o)", " ".join(f"{p}:{o}" for p,o in orders.items()))

    box = range(2051,65536,2)
    counts = {k: sum(k % o in (1, o-1) for o in orders.values()) for k in box}
    selected = [k for k in box if counts[k] >= 14]
    print("box", len(box), "selected", len(selected), "forced histogram",
          sorted(Counter(counts[k] for k in selected).items()))
    if not selected:
        print("maximum in box", max(counts.values()))
        continue
    champion = max(selected, key=counts.get)
    print("max-forcing example k", champion, "primes",
          [p for p,o in orders.items() if champion % o in (1,o-1)])

    full = (1 << len(indices))-1
    seedmask = sum(1 << (n-lo) for n in seed)
    winmask = (1 << 100)-1
    masks = {k: full for k in selected}
    active = selected[:]
    first_no_win = None
    last_prime = None
    for p in primes:
        pts = tables[p] if p in tables else multiples(G,a2,a4,p)
        qr = {j*j % p for j in range(p//2+1)}
        cache = {}
        next_active = []
        for k in active:
            P = pts[k % len(pts)]
            if P is not None:
                num, den = slope_parts(curve,P[0])
                if den % p:
                    L = num * pow(den % p,-1,p) % p
                    if L not in cache:
                        cache[L] = (full if not L else sum(
                            1 << (n-lo) for n in indices if (1+n*L) % p in qr))
                        assert cache[L] & seedmask == seedmask
                    masks[k] &= cache[L]
            if masks[k] != seedmask:
                next_active.append(k)
        active = next_active
        last_prime = p
        if first_no_win is None and all(masks[k].bit_count() < target for k in active):
            first_no_win = p
        if not active:
            break

    def window_bound(mask):
        return max(((mask >> j) & winmask).bit_count() for j in range(1-lo))
    bounds = {m: window_bound(m) for m in set(masks.values())}
    hist = Counter(bounds[m] for m in masks.values())
    print("first prime with all union bounds below target", first_no_win,
          "last sieve prime", last_prime, "non-seed masks left", len(active))
    print("best-window upper-bound histogram", sorted(hist.items()))
    print("surviving target multipliers", [k for k in active if bounds[masks[k]] >= target][:40])
    print("extra-index examples", [(k,[n for n in indices if n not in seed
          and (masks[k] >> (n-lo)) & 1]) for k in active[:8]])
    cert = "".join(f"{k}:{counts[k]}:{masks[k]:x}\n" for k in selected)
    print("sha256 of k:forced:unionmask_hex rows", sha256(cert.encode()).hexdigest())
```
