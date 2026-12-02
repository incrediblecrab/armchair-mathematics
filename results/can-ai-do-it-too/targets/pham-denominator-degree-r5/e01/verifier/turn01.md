```python
from collections import Counter
import sympy as sp

P = tuple(map(int, "0001001011"))
p, D = len(P), 30
rotations = {P[i:] + P[:i] for i in range(p)}
assert len(rotations) == p

def beta(q):
    return tuple(sorted([len(q)] + [v-1 for v in q if v > 1], reverse=True))

def cycle(m):
    def root(bits):
        return tuple(v for i, b in enumerate(bits * (m//p), 1) if (v := m-i+b) > 0)
    roots = {root(b) for b in rotations}
    q = root(P)
    orbit = set()
    while q not in orbit:
        orbit.add(q)
        q = beta(q)
    assert q == root(P) and orbit == roots and len(roots) == p
    return roots

def predecessors(q):
    for i, r in enumerate(q):
        if r < len(q)-1:
            break
        if i and q[i-1] == r:
            continue
        yield tuple(v+1 for v in q[:i]+q[i+1:]) + (1,)*(r-len(q)+1)

def literal_levels(roots, depth):
    seen = set(roots)
    front = set(roots)
    sizes = [len(front)]
    for _ in range(depth):
        front = {s for q in front for s in predecessors(q)} - seen
        seen.update(front)
        sizes.append(len(front))
    return sizes

# Count paths in chronological order, not by inserting runs of a maximum.
# B marks remaining original labels h=m-r; E marks those with two copies.
# C marks the distinct choices for the very next inverse move.
def canonical(B, E, cap, steps_left):
    C = B & ((1 << (cap+1))-1)
    if not C:
        return (0, 0, 0)
    top = C.bit_length()-1
    # From the highest first choice one can rise by at most 2 per move.
    # Nor can one ever cross two consecutive missing labels above it.
    tail = B >> top
    gaps = ~(tail | (tail >> 1))
    stop = min(gaps & -gaps, 1 << (2*steps_left-1))
    keep = (stop << top)-1
    shift = (B & -B).bit_length()-1
    return (B & keep) >> shift, (E & keep) >> shift, C >> shift

def path_counts(m, roots):
    # At time t, L >= m-1-t and appended parts have size <= t.
    assert all(t < m-2-t for t in range(D))
    A = [0]*(D+1)
    for root in roots:
        copies = Counter(m-r for r in root)
        assert max(copies.values()) <= 2
        B = sum(1 << h for h in copies)
        E = sum(1 << h for h in copies if copies[h] == 2)
        states = {canonical(B, E, m-len(root)+1, D): 1}
        A[0] += 1
        for d in range(1, D+1):
            nxt = Counter()
            for (B, E, C), weight in states.items():
                A[d] += C.bit_count()*weight
                if d == D:
                    continue
                while C:
                    bit = C & -C
                    C -= bit
                    key = canonical(B if E & bit else B ^ bit, E & ~bit,
                                    bit.bit_length()+1, D-d)
                    nxt[key] += weight
            states = nxt
    return A

roots = cycle(70)
A = path_counts(70, roots)
a = [A[0]] + [v-u for u, v in zip(A, A[1:])]
assert literal_levels(roots, 11) == a[:12]
print("level coefficients:", a, flush=True)

# Recover the rational function without supplying any claimed polynomial.
x = sp.symbols("x")
for e in range(1, p+1):
    M = sp.Matrix([[a[n-j] for j in range(1, e+1)] for n in range(2*p+1, D+1)])
    rhs = sp.Matrix([-a[n] for n in range(2*p+1, D+1)])
    sol = sp.linsolve((M, rhs))
    if sol != sp.EmptySet:
        q, = sol
        assert not any(v.free_symbols for v in q)
        break
else:
    raise ArithmeticError("no denominator within the theorem's bound")

Q = 1 + sum(v*x**j for j, v in enumerate(q, 1))
prefix = sum(v*x**j for j, v in enumerate(a))
U = sp.rem(prefix*Q, x**(D+1), x)
bound = max(2*p + sp.degree(Q, x), p + sp.degree(U, x))
print("U =", U, "\nQ =", Q)
print("cross-product degree bound:", bound, "vs. vanishing order", D+1)
print("gcd:", sp.gcd(U, Q), "resultant(U,Q):", sp.resultant(U, Q, x))
```
