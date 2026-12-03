```python
from itertools import combinations_with_replacement
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, m):
    return [a | (((m >> i) & 1) << len(A)) for i, a in enumerate(A)] + [m]

def path6(A, count=False):
    def dfs(v, avail, k):
        moves = A[v] & avail
        if k == 1:
            return moves.bit_count()
        total = 0
        for w in bits(moves):
            total += dfs(w, avail & ~A[v] & ~(1 << w), k-1)
            if total and not count:
                break
        return total
    total = 0
    for v in range(len(A)):
        total += dfs(v, ((1 << len(A))-1) ^ (1 << v), 5)
        if total and not count:
            return True
    return total // 2

def component(A, r, allowed):
    seen = front = (1 << r) & allowed
    while front:
        nb = 0
        for v in bits(front):
            nb |= A[v]
        front = nb & allowed & ~seen
        seen |= front
    return seen

def carriers(A):
    whole = (1 << len(A))-1
    if component(A, 0, whole) != whole:
        return 0
    S = component(A, 5, whole & ~(6 | A[1] | A[2]))
    while S & 32:
        bad = 0
        for r in bits(S):
            for c in bits(A[r] & ~S):
                if not A[r] & S & ~A[c]:
                    bad |= 1 << r
                    break
        if not bad:
            return S
        S &= ~bad
    return 0

def check(A, S):
    B = A[:]
    for v in bits(S):
        B = add(B, B[v])
    n = len(B)
    whole = (1 << n)-1
    N = [a | (1 << i) for i, a in enumerate(B)]
    K = component(B, 5, whole & ~(N[1] | N[2]))
    L = component(B, 5, K & ~N[3])
    p6 = path6(B, True)
    print("order/edges/P6/connected", n, sum(a.bit_count() for a in B)//2,
          p6, component(B, 0, whole) == whole)
    assert p6 == 0 and component(B, 0, whole) == whole

    @lru_cache(None)
    def dil(m):
        out = 0
        for v in bits(m):
            out |= N[v]
        return out

    boundary = K & dil(L) & ~L
    print("K/L/boundary", *[list(bits(m)) for m in (K,L,boundary)])
    assert all((B[y] & L) == L and B[y] & 8 for y in bits(boundary))
    W = [K & ~a for a in N]
    hist = []
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D = [dil(m) for m in W]
        T = W[:]
        for c in range(n):
            for d in bits(N[c]):
                T[c] &= D[d]
        if W == T:
            break
        W = T
    print("guarded sizes", hist, "root", bool(W[3] & 32))
    assert W[3] & 32
    for y in bits(boundary):
        replies = N[5] & W[y]
        assert replies and not replies & ~boundary
        print("3 ->", y, "fixed replies", list(bits(replies)))
        for yp in bits(replies):
            next_replies = [(z, list(bits(N[yp] & W[z]))) for z in bits(L)]
            assert all(rs for _, rs in next_replies)
            print("  from", yp, "against z in L:", next_replies)

    rows = np.array(N, dtype=np.uint64)
    V = np.uint64(whole) & ~(rows[:,None,None] | rows[None,:,None] | rows[None,None,:])
    I = tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n), 3)))
    moves = [list(bits(m)) for m in N]
    hist = []
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        vals, inv = np.unique(V, return_inverse=True)
        D = np.array([dil(int(x)) for x in vals], dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(3):
            M = D.swapaxes(0, ax)
            D = np.stack([np.bitwise_and.reduce(M[idx], axis=0) for idx in moves]).swapaxes(0, ax)
        T = V & D
        if np.array_equal(T, V):
            break
        V = T
    print("unrestricted triple sizes", hist, "openings with evasion",
          np.count_nonzero(V[I]), "/", len(I[0]), flush=True)

for name, pins in [('empty',[42,64,164,146,137,0]), ('even',[42,85,242,489,0])]:
    A = [(1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6)]
    for m in pins:
        A = add(A,m)
    n = len(A)
    pool = [m for m in range(1 << n) if not path6(add(A,m))]
    wins = [(m,S) for m in pool if (S := carriers(add(A,m)))]
    print(name, "connected one-new-pin carrier templates", len(wins), flush=True)
    if wins:
        m,S = min(wins, key=lambda item:(item[1].bit_count(),item[0].bit_count(),item[0]))
        print("append", m, "then double", list(bits(S)))
        check(add(A,m), S)
        continue
    first = [m for m in pool if m & 32 and not m & (6|256)] if name == "even" else pool
    total = 0
    best = None
    for m in first:
        H = add(A,m)
        for t in pool:
            if t in first and t < m:
                continue
            if not (m|t) & (1 << (n-1)):
                continue
            for edge in (0,1):
                u = t | (edge << n)
                J = add(H,u)
                S = carriers(J)
                if not S or path6(J):
                    continue
                total += 1
                key = (S.bit_count(),m.bit_count()+u.bit_count(),m,u)
                if best is None or key < best[0]:
                    best = key,J,S
    print(name, "connected two-new-pin carrier templates", total, flush=True)
    if best:
        key,H,S = best
        print("append", key[-2:], "then double", list(bits(S)))
        check(H,S)
```
