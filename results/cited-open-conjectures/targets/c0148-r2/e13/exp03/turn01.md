```python
from collections import Counter
from itertools import accumulate, product
from math import comb, prod

def qproduct(c):
    # Expand a polynomial given as a quotient of products of [k]_q.
    deg = sum((k - 1) * v for k, v in c.items())
    num = prod(k**v for k, v in c.items() if v > 0)
    den = prod(k**(-v) for k, v in c.items() if v < 0)
    assert deg >= 0 and num % den == 0
    e = c.copy()
    e[1] -= sum(c.values())
    t = [1] + [0] * deg
    for k, v in e.items():
        assert k > 0
        for _ in range(max(0, v)):
            for i in range(deg, k - 1, -1):
                t[i] -= t[i - k]
        for _ in range(max(0, -v)):
            for i in range(k, deg + 1):
                t[i] += t[i - k]
    assert t == t[::-1] and min(t) >= 0 and sum(t) == num // den
    return t

def terms(a, H, p):
    h = a + H
    lam = (a - 1, 2, 1)
    # U_p from (5.1), with the common [a-3]! left out until the end.
    u = Counter([a + 2 - 2*p])
    u.update(range(a - 2, a - p))
    u.update(range(H, H + p))
    u.update(2 - i for i in range(p))
    u.update(range(h, h + 2 - p))
    for rem in product(range(p + 1), repeat=3):
        if sum(rem) != p:
            continue
        nu = tuple(v - r for v, r in zip(lam, rem))
        if not (nu[0] >= nu[1] >= nu[2] >= 0):
            continue
        c = u.copy()
        shift = p*a - comb(p, 2) + sum(comb(v, 2) for v in nu)
        # Principal hook-content for s_(nu')(1,q,...,q^(h-1)).
        for i, v in enumerate(nu):
            for j in range(v):
                c[h + i - j] += 1
                c[v - j + sum(w > j for w in nu[i+1:])] -= 1
        cells = [(i, j) for i in range(3) for j in range(nu[i], lam[i])]
        if p == 1:
            c[h] += 1
        elif p == 2:
            (i, j), (k, l) = cells
            if i == k:             # vertical domino after transposition: e_2(Y)
                shift += 1
                c.update([h, h - 1])
                c[2] -= 1
            elif j == l:           # horizontal domino after transposition: h_2(Y)
                c.update([h, h + 1])
                c[2] -= 1
            else:
                c[h] += 2
        yield shift, qproduct(c)

def three(a, H):
    D = (a + H)*(a + 4) + comb(a, 2) + 1 - (a + 2)
    raw = [list(terms(a, H, p)) for p in range(3)]
    lo = min(s for group in raw for s, _ in group)
    hi = D - comb(a - 3, 2) - lo
    ns = []
    for group in raw:
        v = [0] * (hi - lo + 1)
        for s, t in group:
            assert 2*s + len(t) - 1 == lo + hi
            for i, b in enumerate(t, s - lo):
                v[i] += b
        for j in range(2, a - 2):
            diff = v + [0]*j
            for i, b in enumerate(v, j):
                diff[i] -= b
            v = list(accumulate(diff[:-1]))
        assert 2*lo + len(v) - 1 == D and v == v[::-1]
        ns.append(v)
    return D, lo, ns

sizes = list(range(3, 17)) + [24, 32, 48, 64, 96, 128, 192]
offsets = [1, 2, 4, 8, 16]
pos = zero = neg = gaps = 0
first = None
print("Ratio entries are exact floors of 100000*(N1/N0,N2/N0,signed/N0) at floor(D/2).")
for H in offsets:
    rows = []
    for a in sizes:
        D, lo, (u, v, w) = three(a, H)
        f = [x-y+z for x, y, z in zip(u, v, w)]
        pos += sum(t > 0 for t in f)
        zero += 2*lo + f.count(0)
        neg += sum(t < 0 for t in f)
        nz = [i for i, t in enumerate(f) if t]
        if nz:
            gaps += f[nz[0]:nz[-1]+1].count(0)
        if min(f) < 0 and first is None:
            i = next(i for i, t in enumerate(f) if t < 0)
            first = (a, H, lo+i, u[i], v[i], w[i], f[i])
        i = D//2 - lo
        if a in (4, 16, 48, 96, 192):
            rows.append((a, *(100000*t//u[i] for t in (v[i], w[i], f[i]))))
        if H == 1 and a == 4:
            print("Exact example (a,H,D,d,N0,N1,N2,f):",
                  (a,H,D,D//2,u[i],v[i],w[i],f[i]))
    target = (200000*H//(H+2), 100000*H*(H+1)//((H+2)*(H+3)),
              600000//((H+2)*(H+3)))
    print("H =", H, "finite =", rows, "predicted limit =", target, flush=True)
print("Full degree grids: pairs, positive, zero, negative, internal zeros, first negative:",
      len(sizes)*len(offsets), pos, zero, neg, gaps, first)
```
