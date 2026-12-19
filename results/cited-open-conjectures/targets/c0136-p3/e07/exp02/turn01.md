```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, prod

G = 27
f = [factorial(i) for i in range(3 * G + 4)]
df = [1]  # df[d] = (2d+1)!!
for d in range(1, len(f)):
    df.append((2 * d + 1) * df[-1])
choose = [[comb(g, h) for h in range(g + 1)] for g in range(G + 1)]

@lru_cache(maxsize=2048)
def splits(B):
    """Labelled bipartitions grouped by identical exponents."""
    if not B:
        return (((), (), 0, 1),)
    a = B[-1]
    k = B.count(a)
    smaller = splits(B[:-k])
    return tuple(
        (L + (a,) * j, R + (a,) * (k-j), w + j*(a-1), m*c)
        for j in range(k + 1)
        for c in (comb(k, j),)
        for L, R, w, m in smaller
    )

def groups(t):
    i = 0
    while i < len(t):
        j = i + 1
        while j < len(t) and t[j] == t[i]:
            j += 1
        yield i, t[i], j - i
        i = j

class NormalizedDVV(dict):
    # N[t] = 24^g g! prod_i (2t_i+1)!! <prod_i tau_{t_i}>_g.
    def __missing__(self, t):
        n = len(t)
        g, rem = divmod(sum(t) - n + 3, 3)
        assert not rem and 0 <= g <= G and 2*g - 2 + n > 0
        d, R = t[0], t[1:]
        if g == 0:
            z = f[n-3] * prod(df[a] for a in t) // prod(f[a] for a in t)
        elif n == 1:
            z = df[d]
        elif d == 1:
            z = 3 * (2*g + n - 3) * self[R]
        else:
            z = 0
            for i, a, m in groups(R):
                if d + a == 0:
                    continue
                merged = tuple(sorted(R[:i] + R[i+1:] + (d+a-1,)))
                z += m * (2*a+1) * self[merged]
            if d >= 2:
                for u in range((d-2)//2 + 1):
                    v = d - 2 - u
                    z += (12 if u == v else 24) * g * self[(u,v) + R]

                # Pin one labelled mark on the right, removing DVV's 1/2.
                anchor = R[-1:]
                for L, T, w, m in splits(R[:-1]):
                    u0 = (-w-2) % 3
                    if u0 > d-2:
                        continue
                    right = T + anchor
                    h = (w + u0 + 2)//3
                    for u in range(u0, d-1, 3):
                        v = d-2-u
                        z += m * choose[g][h] * self[(u,) + L] * self[(v,) + right]
                        h += 1
        self[t] = z
        return z

N = NormalizedDVV()

def integral(t):
    t = tuple(sorted(t))
    g = (sum(t) - len(t) + 3)//3
    return Fraction(N[t], 24**g * f[g] * prod(df[a] for a in t))

def signature(x):
    """Exact valuation and the residue of the 5-adic unit modulo 25."""
    a, b = x.as_integer_ratio()
    assert a > 0 and b > 0
    v = 0
    while a % 5 == 0:
        a //= 5
        v += 1
    while b % 5 == 0:
        b //= 5
        v -= 1
    return v, a * pow(b, -1, 25) % 25

assert integral((2,2,2)) == Fraction(7,240)
for r in range(3):
    g, q = 23 + 2*r, 11 + r
    R = (4,)*5 + (6,) + (7,)*r + (16,)*3
    assert sum((2,) + R) == 3*g - 3 + 1 + len(R)
    residues = {0}
    for a in R:
        residues |= {(s+a-1) % 3 for s in residues}
    assert 1 not in residues
    print(f"r={r} g={g} q={q}", flush=True)

    # Two string reductions: (i,j) is ordered and i=j is allowed.
    strings = Counter(
        tuple(sorted(a - (k == i) - (k == j) for k, a in enumerate(R)))
        for i in range(len(R)) for j in range(len(R))
    )
    H = sum(m * integral(t) for t, m in strings.items())
    assert H == integral((0,0) + R)
    print("H", H, "(v5,unit25)", signature(H), flush=True)

    rhs = H / 2
    excess = []
    for i, a, m in groups(R):
        t = tuple(sorted(R[:i] + R[i+1:] + (a+1,)))
        J = integral(t)
        c = m * (2*a+1) * (2*a+3)
        assert c % 5 == 0
        rhs += c * J
        print(f"J_{a}", J, "(v5,unit25)", signature(J), flush=True)
        if signature(J)[0] < -q:
            excess.append((t, str(J)))

    I = rhs / 15
    assert I == integral((2,) + R)
    print("I", I, "(v5,unit25)", signature(I), flush=True)
    if signature(I)[0] < -q:
        excess.append(((2,) + R, str(I)))
    print("excess certificates:", excess, flush=True)
```
