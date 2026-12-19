```python
import numpy as np
from fractions import Fraction

def field(m, poly):
    q = 1 << m
    x = np.arange(q, dtype=np.int32)
    mul = np.zeros((q, q), dtype=np.int32)
    for t in range(1, q):
        z = mul[t >> 1]
        mul[t] = ((z << 1) ^ ((z >> (m - 1)) * poly)) ^ (x if t & 1 else 0)
    orbit, t = set(), 1
    while t not in orbit:
        orbit.add(t)
        t = int(mul[2, t])
    assert orbit == set(range(1, q)) and t == 1
    return mul

def score(rows):
    c, a, b = map(list, zip(*rows))
    k, d = b[0], len(rows) - 1
    roots = []
    for t in range(k, -k - 1, -1):
        p, r = 1, t - a[0]
        for j in range(1, d + 1):
            p, r = r, (t - a[j]) * r - b[j - 1] * c[j] * p
        if r == 0:
            roots.append(t)
    assert len(roots) == d + 1 and roots[0] == k
    t = roots[1]
    u = [Fraction(1), Fraction(t, k)]
    for j in range(1, d):
        u.append(((t - a[j]) * u[j] - c[j] * u[j - 1]) / b[j])
    assert (t - a[d]) * u[d] == c[d] * u[d - 1]
    R = {i: i*i*(1 - u[1])/(1 - u[i]) for i in range(d//2 + 1, d + 1)}
    print("intersection array", b[:-1], c[1:], "eigenvalues", roots)
    print("cosines", list(map(str, u)), "eligible scores", {i: str(v) for i, v in R.items()})
    if d >= 5:
        margins = {i: R[i] - max(R[d-1], R[d]) for i in R if i <= d-2}
        best = max(margins.values())
        print("best interior margin", str(best), "at", [i for i in margins if margins[i] == best])

def test(m, poly, h, mul):
    q = 1 << m
    unit, n = q*q, 4*q*q
    # Pack (r,(x,y)) as r*q^2 + x*q + y, in polynomial-basis bit masks.
    steps = range(1 << h, q)
    k = 2 * len(steps)
    xor_shift = mul ^ (np.arange(q, dtype=np.int32)[:, None] << m)
    dist = np.full(n, -1, dtype=np.int16)
    dist[0] = 0
    front = np.array([0], dtype=np.int32)
    sizes, rows, failure = [], [], None
    while front.size:
        j = len(sizes)
        sizes.append(len(front))
        x = (front >> m) & (q - 1)
        plus, minus = (front + unit) & (n - 1), (front - unit) & (n - 1)
        reached = np.zeros(n, dtype=bool)
        back, same, forward = np.zeros((3, len(front)), dtype=np.int16)
        for t in steps:
            delta = xor_shift[t, x]
            # g_t=(1,(t,0)); -g_t=(3,(t,t^2)).
            for nbr in (plus ^ delta, minus ^ delta ^ mul[t, t]):
                reached[nbr] = True
                old = dist[nbr]
                if j:
                    back += old == j - 1
                same += old == j
                forward += old == -1
        assert np.all(back + same + forward == k)
        assert not same.any()  # Parity of r changes on every edge.
        rows.append(tuple(map(int, (back[0], same[0], forward[0]))))
        if failure is None and np.any(back != back[0]):
            vals, idx, freq = np.unique(back, return_index=True, return_counts=True)
            witnesses = []
            for p in (idx[0], idx[-1]):
                v = int(front[p])
                witnesses.append(((v // unit, (v >> m) & (q-1), v & (q-1)),
                                  tuple(map(int, (back[p], same[p], forward[p])))))
            failure = (j, dict(zip(map(int, vals), map(int, freq))), witnesses)
        front = np.flatnonzero(reached & (dist == -1)).astype(np.int32)
        dist[front] = j + 1
    print(f"m={m} poly={poly:#x} h={h} k={k} subgroup={sum(sizes)} d={len(sizes)-1}")
    print("shell sizes", sizes)
    if failure is None:
        score(rows)
    else:
        j, hist, witnesses = failure
        print("first irregular shell", j, "back-count histogram", hist)
        print("(r,x,y) and (back,same,forward):", witnesses)
    print(flush=True)

for m, poly in [(7, 0x83), (8, 0x11d)]:
    mul = field(m, poly)
    for h in (0, 2, m - 2):
        test(m, poly, h, mul)
```
