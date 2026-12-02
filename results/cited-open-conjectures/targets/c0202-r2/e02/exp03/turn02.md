```python
import numpy as np
from functools import cache

n = 53
M = (1 << n) - 1
B, U = "0001", "1001011"
rows = [
    ("10010010101", 624216847290821, 624216847290826),
    ("10010010111", 624216865893941, 624216865893946),
    ("10010011001", 624215773548997, 624215773549018),
    ("10010011011", 624215792152101, 624215792152122),
    ("10010011101", 624216329023021, 624216329023034),
    ("10010011111", 624216310419909, 624216310419922),
    ("10100100101", 624186782519749, 624186782520202),
    ("10100100111", 624186801122421, 624186801122874),
    ("10100101001", 624185708777925, 624185708778394),
    ("10100101011", 624185727380581, 624185727381050),
    ("10100101101", 624186264251501, 624186264251962),
    ("10100101111", 624186245648837, 624186245649298),
    ("10100110011", 624183579896901, 624183579897402),
    ("10100110101", 624184116767821, 624184116768314),
    ("10100110111", 624184098165189, 624184098165682),
    ("10100111001", 624185190509661, 624185190510138),
]

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for d in (1, 2, 4, 8, 16, 32):
        x ^= x >> d
    return x

def rot(x, j):
    return ((x << j) & M) | (x >> (n - j))

def C(x):
    return min(rank(rot(x, j)) for j in range(n))

@cache
def H(T):
    """Number of necklaces, constants included, with minimum rank >= T."""
    assert 0 <= T <= 1 << n
    if T == 1 << n:
        return 0
    bits, word = f"{T:053b}", f"{gray(T):053b}"
    forbidden = tuple(word[:i] + str(1 - int(word[i]))
                      for i, b in enumerate(bits) if b == "1")
    depth = max((len(f) - 1 for f in forbidden), default=0)
    states = {word[:i]: i for i in range(depth + 1)}
    A = np.zeros((len(states), len(states)), dtype=np.int64)
    for p, i in states.items():
        for b in "01":
            s = p + b
            if forbidden and s.endswith(forbidden):
                continue
            while s not in states:
                s = s[1:]
            A[i, states[s]] += 1
    # Row sums of A^k are at most 2^k; all powers used have k <= 53.
    labeled = int(np.linalg.matrix_power(A, n).trace())
    constants = int(T == 0) + int(rank(M) >= T)
    total = labeled + (n - 1) * constants
    assert total % n == 0
    return total // n

assert H(0) == ((1 << n) - 2) // n + 2
assert H(1) == H(0) - 1
assert H(rank(M)) == 1 and H(rank(M) + 1) == 0

def neighbor_bounds(r):
    x = gray(r)
    return [C(x ^ (1 << i)) for i in range(n)]

def predecessor(r):
    p = max([0] + [t for t in neighbor_bounds(r) if t < r])
    target = H(r)
    if H(p + 1) == target:
        return p
    # A closer necklace exists, not necessarily a one-flip neighbor.
    lo, hi = p + 1, r - 1
    while lo < hi:
        m = (lo + hi + 1) // 2
        if H(m) > target:
            lo = m
        else:
            hi = m - 1
    return lo

def successor(r):
    s = min([rank(M)] + [t for t in neighbor_bounds(r) if t > r])
    target = H(r + 1)
    if H(s) == target:
        return s
    lo, hi = r + 1, s - 1
    while lo < hi:
        m = (lo + hi) // 2
        if H(m + 1) < target:
            hi = m
        else:
            lo = m + 1
    return lo

largest = None
fail_word = fail_graph = checked = 0
print("V | predecessor first last successor | entering/leaving Gray XOR")
for v, first, last in rows:
    P = B + U + B + v + B + U + B
    base = rank(int(P, 2)) << 12
    a, d = predecessor(first), successor(last)
    assert a < base <= first <= last < base + 4096 <= d
    xors = []
    for side, r, s in (("enter", a, first), ("leave", last, d)):
        x, y = gray(r), gray(s)
        assert 0 < r < s < rank(M) and C(x) == r and C(y) == s
        h0, h1, h2, h3 = H(r), H(r + 1), H(s), H(s + 1)
        assert h0 == h1 + 1 and h1 == h2 and h2 == h3 + 1
        z = x ^ y
        hd = z.bit_count()
        q = min((x ^ rot(y, j)).bit_count() for j in range(n))
        checked += 1
        fail_word += int(hd != 1)
        fail_graph += int(q != 1)
        cert = (s - r, v, side, r, s, z, hd, q, (h0, h1, h2, h3))
        if largest is None or s - r > largest[0]:
            largest = cert
        if hd != 1 or q != 1:
            print("CANDIDATE:", cert, f"{x:053b}", f"{y:053b}")
        xors.append(z)
    print(v, a, first, last, d, *xors)
print("boundary edges, first-word failures, graph failures:", checked, fail_word, fail_graph)
print("largest (s-r,V,side,r,s,Gray XOR,word distance,graph distance,"
      " [H(r),H(r+1),H(s),H(s+1)]):", largest)
```
