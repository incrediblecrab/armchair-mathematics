```python
from collections import deque

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    k = 1
    while k < x.bit_length():
        x ^= x >> k
        k <<= 1
    return x

def bits(x, n):
    return tuple(map(int, format(x, f"0{n}b")))

def lower_dfa(n, lo):
    # A rotation is below lo iff it starts with one of these forbidden prefixes.
    w = bits(gray(lo), n)
    go, bad = [[-1, -1]], [False]
    for i, bit in enumerate(bits(lo, n)):
        if bit:
            s = 0
            for c in w[:i] + (1 - w[i],):
                if go[s][c] == -1:
                    go[s][c] = len(go)
                    go.append([-1, -1])
                    bad.append(False)
                s = go[s][c]
            bad[s] = True
    fail = [0] * len(go)
    queue = deque()
    for c, v in enumerate(go[0]):
        if v == -1:
            go[0][c] = 0
        else:
            queue.append(v)
    while queue:
        s = queue.popleft()
        bad[s] |= bad[fail[s]]
        for c, v in enumerate(go[s]):
            f = go[fail[s]][c]
            if v == -1:
                go[s][c] = f
            else:
                fail[v] = f
                queue.append(v)
    live = [s for s in range(len(go)) if not bad[s]]
    idx = {s: j for j, s in enumerate(live)}
    return tuple([idx.get(go[s][c], len(live)) for s in live] for c in (0, 1))

def interval_occupied(n, dfa, hi):
    # Is there a word of rank < hi with *every* rotation of rank >= lo?
    # Such periodic words are exactly the length-n closed walks in the live DFA:
    # after n symbols its state is determined by the suffix, not the starting state.
    z, o = dfa
    m = len(z)
    eq = [1 << j for j in range(m)] + [0]
    lt = [0] * (m + 1)
    for c, bit in zip(bits(gray(hi), n), bits(hi, n)):
        keep, flip = dfa[c], dfa[1 - c]
        ne, nl = [0] * (m + 1), [0] * (m + 1)
        for j in range(m):
            v = lt[j]
            if v:
                nl[z[j]] |= v
                nl[o[j]] |= v
            v = eq[j]
            if v:
                ne[keep[j]] |= v
                if bit:
                    nl[flip[j]] |= v
        eq, lt = ne, nl
    return any((lt[j] >> j) & 1 for j in range(m))

def check(n, d):
    q, u = divmod(n, d)
    T, C = 1 << d, 1 << (n - d + 1)
    A, B = "0" * (d - 1) + "1", "0" * (d - 2) + "11"
    H = "0" * (u - 1) + "1" if u else ""
    x = int(A + B * (q - 1) + H if u else A * q, 2)
    y = int(B * q + H, 2)
    a, b = rank(x), rank(y)
    if u:
        r = (1 << (u + 1)) * ((T**(q - 1) - 1) // (T - 1)) + 1
        assert (a, b) == (C - 1 - r, C + r)
    else:
        assert (a, b) == (2 * T**q // (T + 1), 2 * (T**q - 1) // (T - 1))
    mask = (1 << n) - 1
    def rots(w):
        return [((w << s) & mask) | (w >> (n - s)) for s in range(n)]
    xs, ys = rots(x), rots(y)
    assert min(map(rank, xs)) == a and min(map(rank, ys)) == b
    p = next((s for s in range(1, n) if xs[s] == x), n)
    h = (x ^ y).bit_count()
    assert h == min((x ^ v).bit_count() for v in ys) == (1 if u else q)
    assert p == (n if u else d)
    if not u:
        assert (x >> (n - p)).bit_count() == 1

    dfa = lower_dfa(n, a + 1)
    if interval_occupied(n, dfa, b):
        l, r = a + 1, b - 1
        while l < r:
            mid = (l + r) // 2
            if interval_occupied(n, dfa, mid + 1):
                r = mid
            else:
                l = mid + 1
        print("PREDICTION FAILED: n,d,a,actual successor,b =", n, d, a, l, b)
        print("actual successor word =", format(gray(l), f"0{n}b"))
        raise SystemExit
    if n <= 24:
        assert interval_occupied(n, dfa, b + 1)
        assert interval_occupied(n, lower_dfa(n, a), a + 1)
    return u, a, b, h

dense = [(n, d) for n in range(6, 161) for d in range(3, n // 2 + 1)]
sparse = [(n, d) for n in (255, 256, 257, 511, 512, 513, 1023, 1024, 1025)
          for d in sorted({3, 7, n // 3, n // 2})]
for label, cases in (("all cuts n=6..160", dense), ("selected larger cuts", sparse)):
    counts = [0, 0]
    interior = [0, 0]
    for n, d in cases:
        u, a, b, h = check(n, d)
        k = int(u != 0)
        counts[k] += 1
        interior[k] += b - a - 1
        if d == 3 and n in (120, 121):
            print("example n,d,a,b,L,R,displayed=minrot:", n, d, a, b,
                  (1 << (n - d + 1)) - 1 - a, b - (1 << (n - d + 1)), h)
    print(label, "certified counts (divisible,nondivisible):", counts)
    if label.startswith("all"):
        print("total interior ranks excluded in those two classes:", interior)
```
