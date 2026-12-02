```python
from collections import deque
from bisect import bisect_left
from math import gcd

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    t = 0
    while x:
        t ^= x
        x >>= 1
    return t

def rotations(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

# H(T) counts all necklaces, constants included, whose minimum rank is >= T.
def H(n, T):
    child, bad = [{}], [False]
    prefix = []
    prev = 0
    for v in map(int, f"{T:0{n}b}"):
        if v:
            # First rank digit below T: replace this 1 by 0, then apply Gray.
            u = 0
            for bit in prefix + [prev]:
                if bit not in child[u]:
                    child[u][bit] = len(child)
                    child.append({})
                    bad.append(False)
                u = child[u][bit]
            bad[u] = True
        prefix.append(prev ^ v)
        prev = v

    fail = [0] * len(child)
    go = [[0, 0] for _ in child]
    queue = deque()
    for bit, v in child[0].items():
        go[0][bit] = v
        queue.append(v)
    while queue:
        u = queue.popleft()
        bad[u] |= bad[fail[u]]
        for bit in (0, 1):
            if bit in child[u]:
                v = child[u][bit]
                go[u][bit] = v
                fail[v] = go[fail[u]][bit]
                queue.append(v)
            else:
                go[u][bit] = go[fail[u]][bit]

    good = [u for u in range(len(go)) if not bad[u]]
    index = {u: i for i, u in enumerate(good)}
    edges = [tuple(index[v] for v in go[u] if not bad[v]) for u in good]
    divs = {d for d in range(1, n + 1) if n % d == 0}
    trace = dict.fromkeys(divs, 0)
    # A periodic bit sequence determines its suffix-automaton state uniquely.
    # Thus trace[d] counts indexed d-bit words valid on cyclic repetition.
    for start in range(len(edges)):
        row = [0] * len(edges)
        row[start] = 1
        for d in range(1, n + 1):
            nxt = [0] * len(edges)
            for count, dest in zip(row, edges):
                if count:
                    for v in dest:
                        nxt[v] += count
            row = nxt
            if d in divs:
                trace[d] += row[start]
    total = sum(trace[gcd(j, n)] for j in range(n))
    assert total % n == 0
    return total // n

def direct_ranks(n):
    seen, ans = set(), []
    for t in range(1 << n):
        x = gray(t)
        if x not in seen:
            ans.append(t)
            seen.update(rotations(x, n))
    return ans

small = {n: direct_ranks(n) for n in (9, 15)}
Ls = (3, 5, 7, 9, 11, 15, 21, 31, 41)
qs = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
tested = []
print("L q n r s i j H(r+1) H(s) min_rotation_distance", flush=True)
for L in Ls:
    for q in qs:
        n = L * q
        if n > 125:
            continue
        A = "0" + "1" * (L - 1)
        D = "0" + "1" * (L - 3) + "01"
        x, y = int(D * q, 2), int(A * q, 2)
        r, s = rank(x), rank(y)
        rx, ry = list(rotations(x, n)), list(rotations(y, n))
        assert r == min(map(rank, rx)) and s == min(map(rank, ry)) and r < s
        assert len(set(rx)) == L  # D is the primitive root.
        d = min((x ^ z).bit_count() for z in ry)
        assert d == (x ^ y).bit_count() == y.bit_count() - x.bit_count() == q

        b = 1 << L
        a = (b - 2) // 3
        assert rank(int(A, 2)) == a and rank(int(D, 2)) == a - 1
        assert [(r >> (L * h)) % b for h in range(q)] == [
            a - 1 if h % 2 == 0 else b - a for h in range(q)]
        assert all((s >> (L * h)) % b == a for h in range(q))
        k = (r ^ s).bit_length() - 1
        c = ((s >> k) << k)
        i, j = c - 1 - r, s - c
        V, rem = divmod(b ** (q - 1) - 1, b * b - 1)
        assert rem == 0 and k == (q - 1) * L + 1
        assert (i, j) == (a * (b - 1) * V, a * (b + 1) * V)

        hr, hs = H(n, r + 1), H(n, s)
        if n in small:
            ranks = small[n]
            assert [hr, hs] == [len(ranks) - bisect_left(ranks, t)
                                for t in (r + 1, s)]
        if hr != hs:
            print("FAILED consecutiveness:", L, q, r, s, hr, hs, flush=True)
            raise SystemExit
        tested.append((L, q))
        if (L, q) in {(3, 3), (5, 3), (3, 17), (3, 41), (15, 7), (41, 3)}:
            print(L, q, n, r, s, i, j, hr, hs, d, flush=True)
print("Certified parameter pairs:", len(tested))
print("q tested by L:", {L: [q for l, q in tested if l == L] for L in Ls})
```
