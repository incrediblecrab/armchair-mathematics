```python
from collections import Counter
from fractions import Fraction as F
import numpy as np
from sympy import divisors, factorint

def multiply(a, b, polynomial, q):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= polynomial
    return out

def power(a, e, polynomial, q):
    out = 1
    while e:
        if e & 1:
            out = multiply(out, a, polynomial, q)
        a = multiply(a, a, polynomial, q)
        e >>= 1
    return out

def field(m):
    q = 1 << m
    M = q - 1
    primes = tuple(factorint(M))
    for poly in range(q + 1, 2*q, 2):
        if power(2, M, poly, q) == 1 and all(
            power(2, M//p, poly, q) != 1 for p in primes
        ):
            break
    else:
        raise AssertionError("no primitive polynomial")
    def elements():
        x = 1
        for _ in range(M):
            yield x
            x <<= 1
            if x & q:
                x ^= poly
        assert x == 1
    return poly, np.fromiter(elements(), dtype=np.int32, count=M)

def test(m, poly, powers, n):
    M = len(powers)
    t = M // n
    H = powers[::t]
    rep = np.append(powers[:t], np.int32(0))
    cell = np.empty(M + 1, dtype=np.int32)
    cell[powers.reshape(n, t)] = np.arange(t, dtype=np.int32)
    cell[0] = t
    distance = np.full((2, t+1), -1, dtype=np.int16)
    distance[0, t] = 0
    front = np.array([t], dtype=np.int32)
    shell, c = [], []
    while front.size:
        i = len(shell)
        other = distance[1 - i%2]
        has_zero = int(np.any(front == t))
        shell.append((len(front) - has_zero)*n + has_zero)
        reached = np.zeros(t+1, dtype=bool)
        counts = np.empty(len(front), dtype=np.int64)
        block = max(1, 262144//n)
        for start in range(0, len(front), block):
            stop = min(start + block, len(front))
            dest = cell[rep[front[start:stop], None] ^ H]
            counts[start:stop] = (other[dest] == i-1).sum(axis=1) if i else 0
            reached[dest.ravel()] = True
        lo, hi = int(counts.min()), int(counts.max())
        if lo != hi:
            if n == 47:
                print("n=47 rejection: m, primitive polynomial bitmask, shell, shell sizes:",
                      m, hex(poly), i, shell)
                for pos in (counts.argmin(), counts.argmax()):
                    j = int(front[pos])
                    print("  field element (polynomial bitmask), parity, backward neighbors:",
                          hex(int(rep[j])), i%2, int(counts[pos]))
                print("  backward count : number of vertices",
                      {int(v): int(w)*n - (n-1)*int(np.any((counts == v) & (front == t)))
                       for v,w in zip(*np.unique(counts, return_counts=True))})
            return ("non-DR at shell", i)
        c.append(lo)
        front = np.flatnonzero(reached & (other < 0))
        other[front] = i+1

    assert sum(shell) == 2*(M+1)
    d = len(c)-1
    if d < 5:
        return ("DR, small diameter", d)

    # The low coefficient is a nonzero binary linear functional L.
    # L(a*x), a != 0, runs through exactly the nontrivial trace characters.
    ones = (powers.reshape(n,t) & 1).sum(axis=0, dtype=np.int64)
    theta = int(np.abs(n - 2*ones).max())
    b = [n-x for x in c]
    assert b[-1] == 0 and theta < n
    u = [F(1), F(theta,n)]
    for i in range(1,d):
        u.append((theta*u[i] - c[i]*u[i-1])/b[i])
    assert theta*u[d] == c[d]*u[d-1]
    assert all(v > w for v,w in zip(u,u[1:]))
    R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
    if n == 23:
        assert list(R.values()) == [F(77,8), F(1925,141), F(63,4), F(343,23)]
    winners = [i for i in R if R[i] == max(R.values())]
    interior = max(range(d//2+1,d-1), key=R.get)
    print("DR:", "m,n,poly,d,theta =", (m,n,hex(poly),d,theta),
          "shell =", shell, "c =", c, "winning i =", winners,
          "best interior, R_interior, R_(d-1), R_d =",
          (interior, str(R[interior]), str(R[d-1]), str(R[d])))
    if R[interior] > max(R[d-1],R[d]):
        print("COUNTEREXAMPLE:", "u =", list(map(str,u)), "strict margins =",
              [str(interior**2*(1-u[j])-j*j*(1-u[interior])) for j in (d-1,d)])
    return ("DR, eligible", d)

summary = Counter()
for m in [*range(2,19), 23]:
    poly, powers = field(m)
    ns = [47] if m == 23 else [
        int(n) for n in divisors((1<<m)-1)
        if n > 1 and all(pow(2,m//p,int(n)) != 1 for p in factorint(m))
    ]
    for n in ns:
        summary[test(m,poly,powers,n)] += 1
print("Coverage: all ord_n(2) <= 18; additionally n=47.")
print("Total =", sum(summary.values()), "outcomes =", sorted(summary.items()))
```
