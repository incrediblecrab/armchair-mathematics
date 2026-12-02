```python
from collections import Counter
from functools import cache
from math import factorial
import sympy as S

x = S.symbols("x")
def poly(v):
    return S.Poly.from_list(v[::-1], x, domain=S.QQ)
Z, I = poly([0]), poly([1])

def gcd(a, b):
    g = a.gcd(b)
    return g.mul_ground(1 / g.eval(0))

def block(offsets, first):
    counts = Counter(offsets)
    v = sorted(counts)
    c = tuple(counts[i] for i in v)
    assert c[-1] == 1
    n = len(offsets)
    # Pack length counts as digits; every coefficient is at most n!.
    bits = factorial(n).bit_length() + 1
    base = 1 << bits
    def remove(t, j):
        return t[:j] + (t[j]-1,) + t[j+1:]
    @cache
    def tails(t, last):
        return 1 + base * sum(tails(remove(t, j), j) for j in range(len(v))
                              if t[j] and v[j] <= v[last]+2)
    def start(t):
        return base * sum(tails(remove(t, j), j) for j in range(len(v))
                          if t[j] and v[j] in first)
    all_words = start(c)
    with_exit = all_words - start(remove(c, len(v)-1))
    tails.cache_clear()
    def unpack(a):
        return poly([(a >> (bits*i)) % base for i in range(n+1)])
    return unpack(all_words), unpack(with_exit)

def rotation(r):
    p = len(r)
    def b(i): return int(r[(i-1) % p] == "B")
    def d(i): return i-b(i)
    first = {d(i) for i in (1,2,3) if d(i) <= 2-b(0)} - {d(1)}
    if not first:
        return I, Z
    end = next(i for i in range(1, 2*p+2)
               if b(i-1) == b(i) == 1 and not b(i+1) and d(i) >= max(first))
    assert d(end+1) == d(end)+2
    a, e = block([d(i) for i in range(1,end+1)], first)
    return I+a, e

def show(f):
    return [int(z) for z in reversed(f.all_coeffs())]

for m in (2,3,5,6,8):
    P = "BW"*m + "B"
    p = len(P)
    rots = [P[s:] + P[:s] for s in range(p)]
    assert len(set(rots)) == p
    # The fresh block starts with W immediately following the unique BB.
    offsets = [i-(P[(i-1)%p]=="B") for i in range(2,p+2)]
    a, y = block(offsets, {offsets[0]})
    g = gcd(I-y, a)
    X, D = a.exquo(g), (I-y).exquo(g)
    H = [rotation(r) for r in rots]
    A, B, common = Z, Z, D
    for u, v in H:
        A, B, common = A+u, B+v, gcd(common,v)
    summed = gcd(D,B)
    den = D.exquo(summed)
    num = (A*D+B*X).exquo(summed)
    assert gcd(num,den) == I and summed.rem(common).is_zero
    print("m,p =", m,p, "; ascending integer coefficients")
    print("fresh cancellation:",show(g), "D:",show(D))
    print("gcd individual:",show(common), "gcd sum:",show(summed))
    print("H denominator:",show(den), "degree:",den.degree())
    if den.degree() < p:
        print("H numerator:",show(num))
    if summed != common:
        for r,(u,v) in zip(rots,H):
            di = D.exquo(gcd(D,v))
            if not den.rem(di).is_zero:
                print("witness:",r,"B_s:",show(v),"individual denominator:",show(di))
                break
    print(flush=True)
```
