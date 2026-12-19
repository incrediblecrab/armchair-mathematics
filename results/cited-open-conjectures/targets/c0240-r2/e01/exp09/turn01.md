```python
from fractions import Fraction
from itertools import product
import numpy as np

def automaton(r):
    words = ["1"*r + a + "1"*(r+1) + b + "1"*(r+2)
             for a, b in product("01", repeat=2)]
    L = len(words[0])
    states = sorted({w[:j] for w in words for j in range(L)}, key=lambda s: (len(s), s))
    idx = {s: i for i, s in enumerate(states)}
    edges = []
    for i, s in enumerate(states):
        for a in "01":
            t = s + a
            hit = int(t in words)
            while t not in idx:
                t = t[1:]
            edges.append((i, idx[t], hit))
    return L, len(states), edges

def literal(r, m, h):
    pattern = "1"*r + "*" + "1"*(r+1) + "*" + "1"*(r+2)
    B = [i for i, c in enumerate(pattern) if c == "1"]
    masks = [sum(1 << ((i+j) % m) for i in B) for j in range(-h, h+1)]
    counts = [[0]*(2*h+1) for _ in range(2)]
    for s in range(1 << m):
        hits = [int(s & mask == mask) for mask in masks]
        counts[hits[h]][sum(hits)-hits[h]] += 1
    return counts

print("Each row covers 1<=h<=16, 1<=u<=h and max(L,2h+1)<=m<=L+2h.")
print("For fixed r,h,u, every larger m doubles all counts at each step.")
print("Witness format: (m,h,u,admitted,removed,canonical_size).")
for r in range(1, 9):
    L, n, edges = automaton(r)
    # m <= 61, so even the sum of all word counts fits in int64.
    M = np.zeros((2, n, n), dtype=np.int64)
    for i, j, hit in edges:
        M[hit, i, j] += 1
    p = np.eye(n, dtype=np.int64)
    powers = []
    dst = np.array([j for _, j, _ in edges]).reshape(n, 2)
    for g in range(L):
        powers.append(p.T.copy().ravel())
        p = p[dst[:, 0]] + p[dst[:, 1]]
    powers = np.stack(powers)
    # C[b,k] = [z^k] X^h M_b X^h with X=M_0+z M_1.
    C = M[:, None].copy()
    signs = [0, 0, 0]
    active = 0
    best_size = best_trade = None
    best_size_w = best_trade_w = None
    for h in range(1, 17):
        for left in (True, False):
            _, d, _, _ = C.shape
            D = np.zeros((2, d+1, n, n), dtype=np.int64)
            for i, j, k in edges:
                if left:
                    D[:, k:k+d, i, :] += C[:, :, j, :]
                else:
                    D[:, k:k+d, :, j] += C[:, :, :, i]
            C = D
        g0 = max(0, L-2*h-1)
        traces = (C.reshape(2*(2*h+1), n*n) @ powers[g0:].T).reshape(2, 2*h+1, -1)
        for t, g in enumerate(range(g0, L)):
            m = 2*h+1+g
            H = traces[:, :, t].tolist()
            base = 1 << (m-(3*r+3))
            assert sum(H[1]) == base and sum(H[0]) + base == 1 << m
            if m <= 12:
                assert H == literal(r, m, h)
            for u in range(1, h+1):
                A, R = sum(H[0][2*h-u+1:]), sum(H[1][:u])
                gain = A-R
                signs[1 + (gain > 0) - (gain < 0)] += 1
                w = (m, h, u, A, R, base)
                size = Fraction(base+gain, base)
                if best_size is None or size > best_size:
                    best_size, best_size_w = size, w
                if A:
                    active += 1
                    if R == 0:
                        print("POSITIVE", r, w, flush=True)
                    else:
                        trade = Fraction(A, R)
                        if best_trade is None or trade > best_trade:
                            best_trade, best_trade_w = trade, w
                if gain > 0:
                    print("COUNTEREXAMPLE", r, w, "family_size", base+gain, flush=True)
                    raise SystemExit
    print("r", r, "negative/tied/positive", signs, "nonzero admissions", active,
          "max family/canonical", str(best_size), best_size_w,
          "max admitted/removed", str(best_trade), best_trade_w, flush=True)
```
