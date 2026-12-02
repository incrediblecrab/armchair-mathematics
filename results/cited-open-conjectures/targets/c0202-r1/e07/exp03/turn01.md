```python
from itertools import product
from functools import lru_cache
from pysat.formula import IDPool
from pysat.solvers import Solver

# Put h=k-3. Sort and deduplicate {0,a0,...,a6,h,a6+1,h+1},
# then replace each value by its zero-based index. There are at most
# 11 values. This preserves all comparisons and both successor relations:
# no integer can lie strictly between x and x+1. Thus 0..10 is exact.
B = 10
pool = IDPool()
T = pool.id()
clauses = [[T]]
gates = {}

def AND(*lits):
    s = frozenset(lits) - {T}
    if -T in s or any(-v in s for v in s):
        return -T
    if not s:
        return T
    if len(s) == 1:
        return next(iter(s))
    if s not in gates:
        v = gates[s] = pool.id()
        clauses.extend([-v, u] for u in s)
        clauses.append([v] + [-u for u in s])
    return gates[s]

def OR(*lits):
    return -AND(*(-v for v in lits))

# X[i] means X >= i+1.
base = [tuple(pool.id() for _ in range(B)) for _ in range(8)]
for X in base:
    clauses.extend([-X[i], X[i-1]] for i in range(1, B))
clauses.extend([[base[0][0]], [-base[6][-1]], [-base[7][-1]]])
zero = (-T,) * B

def succ(X):
    return (T,) + X[:-1]

@lru_cache(None)
def gt(X, Y):
    return OR(*(AND(x, -y) for x, y in zip(X, Y)))

@lru_cache(None)
def eq(X, Y):
    return AND(-gt(X, Y), -gt(Y, X))

def minimal(Z):
    comparisons = []
    m = len(Z)
    for shift in range(1, m):
        ok = T  # a complete tie is accepted
        for i in reversed(range(m)):
            x, y = Z[i], Z[(i+shift) % m]
            win = gt(x, y) if i % 2 == 0 else gt(y, x)
            ok = OR(win, AND(eq(x, y), ok))
        comparisons.append(ok)
    return AND(*comparisons)

def exempt(Z):
    m = len(Z)
    return OR(*(AND(*(eq(Z[i], Z[i % d]) for i in range(d, m)))
                for d in range(1, m, 2) if m % d == 0))

S, a6, h = tuple(base[:6]), base[6], base[7]
U1 = S + (succ(a6), succ(h))
U2 = S + (succ(a6), h, zero)
V1 = S + (a6, zero, succ(h))
V2 = S + (a6, zero, h, zero)
flags = tuple(map(minimal, (U1, U2, V1, V2)))
ex1, ex2 = exempt(U1), exempt(U2)

def rank(w):
    r = p = 0
    for bit in w:
        p ^= int(bit)
        r = 2*r + p
    return r

def direct(vals):
    *a, h = vals
    k = h + 3
    P = ''.join('0'*v + '1' for v in a[:6]) + '0'*a[6]
    n = len(P) + 1 + k
    C = (rank(P) << (k+1)) + (1 << k)
    words, rotations = {}, {}
    for d in range(-3, 3):
        t = C + d
        w = words[d] = format(t ^ (t >> 1), f'0{n}b')
        rotations[d] = [rank(w[j:] + w[:j]) for j in range(n)]
        assert rotations[d][0] == t
    sig = tuple(min(rotations[d]) == C+d for d in (-2, -3, 1, 2))
    assert all(min(rotations[d]) < C+d for d in (-1, 0))
    return n, C, words, rotations, sig

with Solver(name='g4', bootstrap_with=clauses) as solver:
    def values():
        pos = set(solver.get_model())
        return tuple(sum(bit in pos for bit in X) for X in base)

    possible = []
    for sig in product((False, True), repeat=4):
        if solver.solve(assumptions=[f if b else -f for f, b in zip(flags, sig)]):
            assert direct(values())[-1] == sig
            possible.append(''.join(str(int(b)) for b in sig))
    print("Attainable M signatures in order U1,U2,V1,V2:", *possible)

    u1, u2, v1, v2 = flags
    for name, assumptions, exc, lo, hi in [
        ("C-2 -> C+2", [u1, -v1, v2], ex1, -2, 2),
        ("C-3 -> C+1", [u2, -u1, v1], ex2, -3, 1),
    ]:
        for label, extra in [('unrestricted', []), ('nonexempt', [-exc])]:
            sat = solver.solve(assumptions=assumptions + extra)
            print(name, label, 'SAT' if sat else 'UNSAT')
            if not sat:
                continue
            vals = values()
            n, C, ws, rs, _ = direct(vals)
            w, v = ws[lo], ws[hi]
            p = next(p for p in range(1, n+1) if w == w[p:] + w[:p])
            actual_exc = p < n and w[:p].count('1') % 2 == 1
            assert actual_exc == (exc in solver.get_model())
            assert min(rs[lo]) == C+lo and min(rs[hi]) == C+hi
            assert all(min(rs[d]) < C+d for d in range(lo+1, hi))
            dist = [(int(w,2) ^ int(v[j:]+v[:j],2)).bit_count() for j in range(n)]
            print("a0..a6 =", vals[:7], "k =", vals[7]+3, "n =", n, "C =", C)
            print("endpoints:", (C+lo, w), (C+hi, v))
            print("endpoint rotation ranks:", rs[lo], rs[hi])
            print("interior (rank, lowering shift, lowered rank):",
                  [(C+d, rs[d].index(min(rs[d])), min(rs[d])) for d in range(lo+1, hi)])
            print("predecessor period, root weight, exempt:", p, w[:p].count('1'), actual_exc)
            print("relative Hamming distances:", dist)
```
