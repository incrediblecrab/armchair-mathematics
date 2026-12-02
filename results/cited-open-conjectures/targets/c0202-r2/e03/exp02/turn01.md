```python
from bisect import bisect_left
from collections import deque
from functools import cache
from math import gcd

def gray(t):
    return t ^ (t >> 1)

def rank(x, n):
    k = 1
    while k < n:
        x ^= x >> k
        k *= 2
    return x

def rotations(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

@cache
def burnside(n):
    return {d: sum(gcd(i, n // d) == 1 for i in range(1, n // d + 1))
            for d in range(1, n + 1) if n % d == 0}

def avoiding(n, forbidden):
    # Aho-Corasick automaton; delete states having a forbidden suffix.
    go, fail, bad = [[-1, -1]], [0], [False]
    for w in forbidden:
        t = 0
        for bit in w:
            a = int(bit)
            if go[t][a] == -1:
                go[t][a] = len(go)
                go.append([-1, -1])
                fail.append(0)
                bad.append(False)
            t = go[t][a]
        bad[t] = True
    queue = deque()
    for a, u in enumerate(go[0]):
        if u == -1:
            go[0][a] = 0
        else:
            queue.append(u)
    while queue:
        t = queue.popleft()
        bad[t] |= bad[fail[t]]
        for a, u in enumerate(go[t]):
            if u == -1:
                go[t][a] = go[fail[t]][a]
            else:
                fail[u] = go[fail[t]][a]
                queue.append(u)
    live = [t for t in range(len(go)) if not bad[t]]
    idx = {t: i for i, t in enumerate(live)}
    edges = [(i, idx[u]) for i, t in enumerate(live) for u in go[t] if u in idx]

    # Pack all starting states into separate digits, without carries.
    # trace(M^d) counts labeled d-periodic strings avoiding the cyclic factors.
    width, m = n + 1, len(live)
    mask = (1 << width) - 1
    paths = [1 << (width * i) for i in range(m)]
    weights, total = burnside(n), 0
    for d in range(1, n + 1):
        nxt = [0] * m
        for i, j in edges:
            nxt[j] += paths[i]
        paths = nxt
        if d in weights:
            tr = sum((z >> (width * i)) & mask for i, z in enumerate(paths))
            total += weights[d] * tr
    assert total % n == 0
    return total // n

def H(n, T):
    bits = f"{T:0{n}b}"
    return avoiding(n, [f"{gray(int(bits[:i] + '0', 2)):0{i+1}b}"
                        for i in range(n) if bits[i] == '1'])

@cache
def direct(n):
    seen, first = set(), []
    for t in range(1 << n):
        x = gray(t)
        if x not in seen:
            first.append(t)
            seen.update(rotations(x, n))
    return first

def run():
    tested = prime53plus = direct_checks = 0
    by_q = {}
    largest = (0, None)
    for n in range(5, 102, 2):
        for L in range(3, n, 2):
            q = n // L
            q -= (q % 2 == 0)
            h = n - q * L
            if h == 0:
                continue
            assert q >= 1 and 0 < h < 2 * L and h % 2 == 0
            A, D, U = '0'+'1'*(L-1), '0'+'1'*(L-3)+'01', '0'+'1'*(h-1)
            P, F = int(D+A*(q-1)+U, 2), int(A*q+U, 2)
            r, s = rank(P, n), rank(F, n)
            cr = min(rank(x, n) for x in rotations(P, n))
            cs = min(rank(x, n) for x in rotations(F, n))
            hr, hs = H(n, r+1), H(n, s)
            # Any forbidden short even gap starts a rotation below F:
            # at the first differing prefix-parity bit it has 0 instead of 1.
            # Thus {C >= s} is a subset of this independently counted stratum.
            strata = avoiding(n, ['0'+'1'*e+'0' for e in range(0, L-1, 2)])
            k = (r ^ s).bit_length() - 1
            c = (s >> k) << k
            i, j = c-1-r, s-c
            b, v = 1 << L, 1 << h
            a = (b-2)//3
            offset = v*a*((b**(q-1)-1)//(b-1)) + (v-1)//3
            ok = (cr == r < s == cs and hr == hs == strata and
                  s == v*a*((b**q-1)//(b-1))+(v-1)//3 and
                  i == j == offset and P ^ F == 1 << k and k == n-L+1)
            if n <= 15:
                ranks = direct(n)
                assert [hr, hs] == [len(ranks)-bisect_left(ranks, t)
                                    for t in (r+1, s)]
                direct_checks += 1
            if not ok or (n == 53 and L in (9, 11)):
                print("case n,L,q,h; r,s; C(P),C(F); H(r+1),H(s),stratum; i,j; Gray XOR:",
                      (n,L,q,h), (r,s), (cr,cs), (hr,hs,strata), (i,j), P^F,
                      "PASS" if ok else "FAIL", flush=True)
            if not ok:
                return
            tested += 1
            prime53plus += n >= 53 and all(n%d for d in range(2, 1+int(n**0.5)))
            by_q[q] = by_q.get(q, 0) + 1
            if j > largest[0]:
                largest = j, (n,L,q,h,r,s,hs)
    print("All passed. Boundaries, prime-length boundaries at n>=53, direct cross-checks:",
          tested, prime53plus, direct_checks)
    print("Counts by q:", sorted(by_q.items()))
    print("Largest common offset; (n,L,q,h,r,s,H(s)):", largest)

run()
```
