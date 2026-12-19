```python
from itertools import product
from math import isqrt

def pi(w, parity=0):
    out = []
    for b in w:
        parity ^= int(b)
        out.append(str(parity))
    return "".join(out)

def rank(w):
    return int(pi(w), 2)

def gray(r):
    return r ^ (r >> 1)

def canonical(w):
    return min(rank(w[j:] + w[:j]) for j in range(len(w)))

def cut(r, s):
    k = (r ^ s).bit_length() - 1
    c = (s >> k) << k
    return k, c - 1 - r, s - c

def H(n, threshold):
    # Count necklaces whose every rotation has rank >= threshold.
    bits = f"{threshold:0{n}b}"
    w = f"{gray(threshold):0{n}b}"
    forbidden = {w[:j] + str(1 - int(w[j]))
                 for j, b in enumerate(bits) if b == "1"}
    m = max(map(len, forbidden))
    states = [w[:j] for j in range(m)]
    edges = []
    for i, u in enumerate(states):
        for b in "01":
            v = u + b
            if not any(v.endswith(z) for z in forbidden):
                j = next(j for j in reversed(range(m)) if v.endswith(states[j]))
                edges.append((i, j))
    # A cyclically allowed word determines exactly one closed state walk:
    # its state is the longest suffix that is a proper forbidden prefix.
    trace = 0
    for start in range(m):
        v = [0] * m
        v[start] = 1
        for _ in range(n):
            nxt = [0] * m
            for i, j in edges:
                nxt[j] += v[i]
            v = nxt
        trace += v[start]
    constants = sum(rank(b * n) >= threshold for b in "01")
    q, rem = divmod(trace - constants, n)
    assert rem == 0
    return q + constants

def test(n, L, d):
    A, B, T = "0" + "1" * (L - 1), "01", "11"
    f = (n - L) // 2 - 1

    # Generate every cyclic slot placement independently of the predicted order.
    extras = set()
    for a in range(d + 1):
        for b in range(d - a + 1):
            for pairs in product((B, T), repeat=d):
                v = A + "".join(pairs[:a]) + A + "".join(pairs[a:a+b])
                extras.add(canonical(v + A + "".join(pairs[a+b:])))
    extras = sorted(extras)
    xy = [(B, T), (B, B), (T, B), (T, T)]
    predicted = ([A * 3 + B, A * 3 + T] if d == 1 else
                 [A * 3 + x + y for x, y in xy] +
                 [A * 2 + x + A + y for x, y in xy])
    assert [f"{gray(r):0{n}b}" for r in extras] == predicted
    assert all((gray(r) ^ gray(s)).bit_count() == 1
               for r, s in zip(extras, extras[1:]))

    # Certify minimality simultaneously for all AB{B,T}^f. Every other
    # zero starts an odd gap; a rotation starting with one loses immediately.
    pref = pi(A + "0")
    for h in range(1, n - 1, 2):
        rival = pi("0" + "1" * h + "0")
        z = min(len(pref), len(rival))
        assert pref[:z] < rival[:z], (n, h)

    # In either entering parity the two physical choices realize precisely
    # rank digits 01 and 10. Thus every string of f such digits occurs once.
    for parity in (0, 1):
        assert {pi(B, parity), pi(T, parity)} == {"01", "10"}
    ones = (4**f - 1) // 3
    base = rank(A + B) * 4**f
    lo, hi = base + ones, base + 2 * ones
    assert lo == rank(A + B + T * f) and extras[-1] < lo

    # One exact representative per carry length suffices: changing the
    # common leading digits preserves both the rank XOR and cut offsets.
    cube_edges = 0
    for t in range(f):
        h = (4**t - 1) // 3
        r, s = lo + h, lo + 4**t
        assert cut(r, s) == (2*t + 1, h, h)
        assert gray(r) ^ gray(s) == 1 << (2*t + 1)
        cube_edges += 1 << (f - t - 1)
    assert cube_edges == (1 << f) - 1

    r, s = extras[-1], lo
    k, i, j = cut(r, s)
    assert k == L + 1 and i == j == ((1 << k) - 1) // 3
    assert gray(r) ^ gray(s) == 1 << k

    # Independent full-order certificates, not just projected adjacency.
    a, b = H(n, extras[0]), H(n, hi + 1)
    hr, hs = H(n, r + 1), H(n, s)
    count = len(extras) + (1 << f)
    assert a - b == count and hr == hs, (n, a, b, count, hr, hs)
    print(f"n={n} L={L} d={d} extras={len(extras)} cube=2^{f} "
          f"edges={count-1} H(first)-H(last+1)={a}-{b} "
          f"bridge=({r},{s}) H(r+1)=H(s)={hs} k={k} i=j={i}",
          flush=True)
    return count - 1

total = 0
for n in [*range(23, 62, 2), 101, 103]:
    if any(n % p == 0 for p in range(2, isqrt(n) + 1)):
        continue
    for d in (1, 2):
        L, rem = divmod(n - 2*d, 3)
        if rem == 0 and L >= 7 and L % 2:
            total += test(n, L, d)
print("Total certified internal edges:", total)
```
