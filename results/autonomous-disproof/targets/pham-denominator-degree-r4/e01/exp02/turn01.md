```python
from collections import Counter
from itertools import product
from math import comb
import sympy as sp

x = sp.symbols("x")
def poly(v):
    return sp.Poly(v, x, domain=sp.ZZ)
zero, one, X = map(poly, (0, 1, x))
powers = (one, X, X**2)

def normalized(p):
    assert abs(p.nth(0)) == 1
    return p if p.nth(0) == 1 else -p

def step(states, cap, start=False):
    out = {}
    for (u, v), weight in states.items():
        slots = u + v + int(start)
        for j in range(1 + (cap if slots else 0)):
            ways = comb(slots + j - 1, j) if j else 1
            key = (v, j)
            out[key] = out.get(key, zero) + weight * powers[j] * ways
    return out

def finite_counts(w, t, depth=4):
    p = len(w)
    m = p * ((3*depth + 5 + p - 1)//p)
    rows = tuple(m-i+w[(t+i-1) % p] for i in range(1, m+1))
    frontier = [tuple(q for q in rows if q)]
    counts = [1]
    for _ in range(depth):
        nxt = []
        for rows in frontier:
            ell = len(rows)
            for i, q in enumerate(rows):
                if q < ell - 1:
                    break
                if i and rows[i-1] == q:
                    continue
                nxt.append(tuple(a+1 for a in rows[:i]+rows[i+1:]) + (1,)*(q-ell+1))
        frontier = nxt
        counts.append(len(nxt))
    return counts

def analyze(w):
    p = len(w)
    cap = [1-w[i-1]+w[i] for i in range(p)]
    r = next(i for i in range(p) if (cap[i-1], cap[i]) in ((1,0), (0,1)))
    live, dead = (cap[r-1], cap[r]), (0,0)
    states = {live: one}
    for h in range(1, p+1):
        states = step(states, cap[(r+h) % p])
    assert set(states) == {live, dead}
    D, F = states[dead], states[live]
    Q = one-F
    roots = []
    for t in range(p):
        end = 2 + (r-t-2) % p
        states = {dead: one}
        for h in range(end+1):
            c = w[t] if h == 0 else cap[(t+h) % p]
            states = step(states, c, h <= 2-w[t-1])
        assert set(states) == {live, dead}
        A, B = states[dead], states[live]
        N = A*Q+B*D
        counts = finite_counts(w, t)
        for i in range(len(counts)):
            assert N.nth(i) == sum(Q.nth(j)*counts[i-j] for j in range(i+1))
        roots.append((A, B, N, normalized(Q.exquo(Q.gcd(N)))))
    L = one
    for _, _, _, den in roots:
        L = normalized(L.lcm(den))
    As = sum((v[0] for v in roots), zero)
    Bs = sum((v[1] for v in roots), zero)
    Ns = As*Q+Bs*D
    Hn = (one-X)*Ns
    ds = normalized(Q.exquo(Q.gcd(Ns)))
    dh = normalized(Q.exquo(Q.gcd(Hn)))
    return dict(w="".join(map(str,w)), r=r, live=live, D=D, F=F, Q=Q,
                roots=roots, As=As, Bs=Bs, L=L, ds=ds, dh=dh,
                Hnum=Hn.exquo(Q.exquo(dh)), loss=L.exquo(ds))

results = []
for m in range(3, 9):
    batch = []
    for z in product((0,1), repeat=m):
        w = z + tuple(1-b for b in z)
        rotations = {w[t:]+w[:t] for t in range(2*m)}
        if len(rotations) == 2*m and w == min(rotations):
            batch.append(analyze(w))
    results.extend(batch)
    print("half-length", m, "classes", len(batch),
          "(root LCM degree, sum degree, H degree):counts",
          dict(Counter((a["L"].degree(), a["ds"].degree(), a["dh"].degree()) for a in batch)),
          "reducible Q", sum(sum(e for _,e in a["Q"].factor_list()[1]) > 1 for a in batch),
          "gcd(Q,sum B)=1", sum(a["Q"].gcd(a["Bs"]).degree() == 0 for a in batch))

def fac(p):
    return sp.factor(p.as_expr())

def valuation(p, f):
    e = 0
    while p.rem(f).is_zero:
        p = p.exquo(f)
        e += 1
    return e

hits = [a for a in results if a["L"].degree() == len(a["w"]) and
        any(f.eval(1) != 0 for f,_ in a["loss"].factor_list()[1])]
smaller = [a for a in results if a["dh"].degree() < len(a["w"])]
print("phase-cancellation hits:", [a["w"] for a in hits])
print("all degree deficits:", [(a["w"], a["dh"].degree()) for a in smaller])

a = (hits or smaller or results)[0]
print("certificate example P =", a["w"], "zero-based cut r =", a["r"], "live =", a["live"])
for key in ("D","F","Q","As","Bs","L","ds","dh","loss","Hnum"):
    print(key, "=", fac(a[key]))
print("gcd(Q,D) =", fac(a["Q"].gcd(a["D"])),
      "gcd(Q,sum B) =", fac(a["Q"].gcd(a["Bs"])))
for f,e in a["loss"].factor_list()[1]:
    t = next(i for i,v in enumerate(a["roots"]) if valuation(v[3], f) > valuation(a["ds"], f))
    A,B,N,den = a["roots"][t]
    print("lost factor", fac(f), "lost multiplicity", e, "witness left rotation", t,
          "A =", fac(A), "B =", fac(B), "reduced root denominator =", fac(den))
```
