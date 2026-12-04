```python
from fractions import Fraction
from math import isqrt
import numpy as np
from sympy import primerange

def witness(c, p, m, inv):
    a = b = w = 1
    for r in range(2, m + 1):
        a, b = b, (((2*r - 1) * (1 if r & 1 else c) * b
                    - (r - 1)*a) * inv[r]) % p
        if not b:
            return 0
        w = w*b % p
    return w

def census(cs, p, end, inv):
    # first[c] = 0 represents a linear factor still present in G.
    a = np.ones_like(cs)
    b = a.copy()
    first = np.zeros(len(cs), dtype=np.int32)
    I = 0
    for r in range(2, end + 1):
        u, v = (2*r - 1)*inv[r] % p, (r - 1)*inv[r] % p
        a, b = b, ((u if r & 1 else u*cs)*b - v*a) % p
        hit = b == 0
        I += int(np.count_nonzero(hit))
        first[hit & (first == 0)] = r
    return first, I

def independent_product(c, p, m):
    # [t^r](1-2ct+ct^2)^m = c^ceil(r/2) Q_r(c) for r <= m.
    # After modular reduction each convolution entry is <= (m+1)(p-1)^2.
    assert (m + 1)*(p - 1)**2 < 2**63
    def mul(a, b):
        return np.convolve(a, b)[:m+1] % p
    f = np.array([1], dtype=np.int64)
    g = np.array([1, -2*c % p, c], dtype=np.int64)
    e = m
    while e:
        if e & 1:
            f = mul(f, g)
        e >>= 1
        if e:
            g = mul(g, g)
    w, scale, ci = 1, 1, pow(c, -1, p)
    for r, z in enumerate(f):
        if r & 1:
            scale = scale*ci % p
        w = w*int(z)*scale % p
    return w

def field(p):
    m = (p - 1)//2
    t = np.arange(1, m + 1, dtype=np.int64)
    sq = np.zeros(p, dtype=bool)
    sq[0] = True
    sq[t*t % p] = True
    inv = [0, 1] + [0]*(m - 1)
    for r in range(2, m + 1):
        inv[r] = p - (p//r)*inv[p % r] % p
    return m, sq, inv

rows = []
for p in map(int, primerange(13, 2*96**2 + 2)):
    m, sq, inv = field(p)
    k = 1 + isqrt(m - 1)
    R, h = 2*k, k*k - m
    assert R <= m
    M = int(np.count_nonzero(sq[3:4*k:4]))
    if h == 0:
        assert p % 3 == 1 and sq[2*k-1] == sq[2*k+1]
    cs = np.flatnonzero(~sq)
    assert len(cs) == m
    A = B = S = None
    candidates = cs
    if M <= h:
        first, I = census(cs, p, R, inv)
        C = int(np.count_nonzero(first))
        A, B, S = k*k - I, I - C, m - C
        assert A >= M and S == A + B - h
        candidates = cs[first == 0]
    # Discarding a prefix does not decide the full cutoff: certify it separately.
    for ci in candidates:
        c = int(ci)
        w = witness(c, p, m, inv)
        if w:
            assert pow(c, m, p) == p - 1
            break
    else:
        first, _ = census(cs, p, m, inv)
        assert np.all(first > 0)
        print("COUNTEREXAMPLE p,k,h,R,M =", p,k,h,R,M)
        print("Complete (nonresidue, first vanishing rank) certificate:",
              list(zip(cs.tolist(), first.tolist())))
        raise SystemExit
    rows.append(dict(p=p,m=m,k=k,h=h,R=R,M=M,A=A,B=B,S=S,c=c,W=w))

print("All-rank witnesses:", len(rows), "prime range:", rows[0]['p'], rows[-1]['p'])
print("h=0 boundary primes:", [x['p'] for x in rows if x['h'] == 0])
selected = {2053}
for lo, hi in [(3,16), (17,32), (33,64), (65,96)]:
    band = [x for x in rows if lo <= x['k'] <= hi]
    ok = [x for x in band if x['S'] is not None]
    print("k band, total primes, M>h, M<=h:", (lo,hi), len(band), len(band)-len(ok), len(ok))
    if not ok:
        continue
    near = min(ok, key=lambda x: (Fraction(x['h'], x['k']), x['p']))
    frac = min(ok, key=lambda x: (Fraction(x['S'], x['m']), x['p']))
    gap = min(ok, key=lambda x: (x['S'], x['p']))
    print("  min feasible h/k:", near['h'], "/", near['k'], "at", near['p'],
          "; min S_R/m:", frac['S'], "/", frac['m'], "at", frac['p'],
          "; min S_R:", gap['S'], "at", gap['p'])
    print("  sum S_R / sum m:", sum(x['S'] for x in ok), "/", sum(x['m'] for x in ok),
          "; feasible with 2h<k:", sum(2*x['h'] < x['k'] for x in ok))
    selected.update(x['p'] for x in (near,frac,gap))

print("Selected exact profiles: p k h R M A B S_R S_m m c W")
for x in rows:
    p = x['p']
    if p not in selected:
        continue
    m, sq, inv = field(p)
    cs = np.flatnonzero(~sq)
    first, _ = census(cs, p, m, inv)
    Sfull = int(np.count_nonzero(first == 0))
    assert int(cs[first == 0][0]) == x['c']
    assert independent_product(x['c'], p, m) == x['W'] != 0
    print(*(x[t] for t in ('p','k','h','R','M','A','B','S')), Sfull, m, x['c'], x['W'])
```
