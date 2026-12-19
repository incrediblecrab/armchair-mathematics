```python
from itertools import combinations_with_replacement
import numpy as np

n = 57
D = (0, 1, 3, 13, 32, 36, 43, 52)
O = sorted({tuple(sorted({(s*t*a) % n for s in (-1, 1) for t in (1, 7, 49)}))
            for a in range(1, n)}, key=min)
def bits(xs):
    return sum(1 << x for x in xs)

def graph(a, b):
    P, L = [{x for j, o in enumerate(O) if m >> j & 1 for x in o} for m in (a,b)]
    return ([bits((i+x) % n for x in P) | bits(n+(i+x) % n for x in D) for i in range(n)]
            + [bits(n+(j+x) % n for x in L) | bits((j-x) % n for x in D) for j in range(n)])

def has_path(A, r):
    def dfs(v, blocked, left):
        u = A[v] & ~blocked
        if left == 1:
            return bool(u)
        blocked |= A[v] | (1 << v)
        while u:
            bit = u & -u
            u ^= bit
            if dfs(bit.bit_length()-1, blocked, left-1):
                return True
        return False
    return dfs(r, 1 << r, 6)

# Recover explicit mask pairs from the eight certified unordered survivors.
free = []
for a,b in combinations_with_replacement((0,292,511,512,731,1023), 2):
    A = graph(a,b)
    if not has_path(A, 0) and not has_path(A, n):
        free.append((a,b))
if len(free) != 8:
    for b in range(511,1024):
        if (511,b) not in free:
            A = graph(511,b)
            if not has_path(A,0) and not has_path(A,n):
                free.append((511,b))
assert len(free) == 8
print("P7-free unordered pairs:", sorted(free), flush=True)

def game(A, c):
    V = len(A)
    nb = [np.array([j for j in range(V) if j == i or row >> j & 1], dtype=np.intp)
          for i,row in enumerate(A)]
    eye = np.eye(V, dtype=bool)
    occ = eye if c == 1 else eye[:,None,:] | eye[None,:,:]

    def quantify(T, axis, op):
        src = np.ascontiguousarray(np.moveaxis(T, axis, 0))
        out = np.empty_like(src)
        for i, ns in enumerate(nb):
            out[i] = op(src[ns], axis=0)
        return np.moveaxis(out, 0, axis)

    # W[C,r]: capture within t cop turns when cops move next.
    W = occ.copy()
    t = 0
    while True:
        t += 1
        nxt = occ | quantify(W, -1, np.all)  # capture now or win after EVERY robber reply
        for axis in range(c):                # EXISTS a legal joint cop move, passes included
            nxt = quantify(nxt, axis, np.any)
        assert not np.any(W & ~nxt)
        openings = np.argwhere(nxt.all(axis=-1))
        if len(openings):
            return True, t, tuple(map(int, openings[0])), len(openings)
        if np.array_equal(nxt, W):
            return False, t-1, None, int(W.sum())
        W = nxt

for a,b in sorted(free):
    A = graph(a,b)
    one = game(A,1)
    two = None if one[0] else game(A,2)
    print((a,b), "W1:", one, "W2:", two, flush=True)
print("Winning tuple: (True, optimal worst-case cop turns, first opening, number of labeled optimal openings).")
print("Losing tuple: (False, fixed-point rank, None, number of winning cop-turn states).")
```
