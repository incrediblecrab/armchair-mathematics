```python
from collections import Counter, defaultdict
import numpy as np
from sympy import Matrix

E = np.eye(8, dtype=np.int64)
G = 2 * E
for i, j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]:
    G[i,j] = G[j,i] = -1
k = 2
I = [i for i in range(8) if i != k]
Gi = np.array(Matrix(G).inv().tolist(), dtype=np.int64)
assert np.array_equal(G @ Gi, E)
lam, rho = Gi[:,k], Gi.sum(axis=1)
S = [E - np.outer(E[i], G[i]) for i in range(8)]

def key(a):
    return tuple(map(int, a))

def word(g):
    rev = []
    while not np.array_equal(g, E):
        i = int(np.flatnonzero(g.sum(axis=0) < 0)[0])
        rev.append(i)
        g = g @ S[i]
    return tuple(reversed(rev))

def product(w):
    g = E
    for i in w:
        g = g @ S[i]
    return g

def wt(w):
    return ''.join(str(i+1) for i in w) or 'e'

def rt(a):
    return ''.join(map(str, key(a)))

roots = set(map(key, E))
todo = list(roots)
while todo:
    a = np.array(todo.pop())
    for s in S:
        b = key(s @ a)
        if b not in roots:
            roots.add(b)
            todo.append(b)
B = np.array(sorted(a for a in roots if min(a) >= 0))
R = np.array([E - np.outer(a, a @ G) for a in B])
PI = B[B[:,k] == 0]
assert (len(roots), len(B), len(PI)) == (240, 120, 14)

# The omitted reflections at Omega*g are exactly those with r*lambda = g*lambda.
omitted = Counter(map(key, lam - R @ lam))
zero = (0,)*8
assert omitted[zero] == 14 and len(omitted) == 107
assert all(n == 1 for p,n in omitted.items() if p != zero)

def witness(uw):
    # All subword images, processed from the right. Once a positive witness
    # appears we can stop; until then there are at most 107 distinct states.
    states = {zero: ()}
    for i in reversed(uw):
        nxt = states.copy()
        for p, cw in states.items():
            a = list(p)
            a[i] += int(i == k) - int(G[i] @ p)
            q = tuple(a)
            if q not in omitted:
                return (i,) + cw
            nxt.setdefault(q, (i,) + cw)
        states = nxt
    return None

hs = [E]
seen = {E.tobytes()}
for h in hs:
    for i in I:
        g = h @ S[i]
        if g.tobytes() not in seen:
            seen.add(g.tobytes())
            hs.append(g)
H = np.array(hs)
assert len(H) == 1440
hrho = (H @ rho).T
bits = 1 << np.arange(len(PI), dtype=np.int64)
bit = {key(a): int(b) for a,b in zip(PI,bits)}
hmask = []
for h in H:
    mask = 0
    for j in I:
        a = h[:,j]
        assert key(a) in bit or key(-a) in bit
        if key(a) in bit:
            mask |= bit[key(a)]
    hmask.append(mask)
hmask = np.array(hmask)
# At b=u*h, u right-I-minimal, K consists of j in I with h(alpha_j)>0.
# hmask records precisely those positive h(alpha_j), not merely their indices.

by_min = defaultdict(list)
by_coeff = Counter()
all_h_counts = Counter()
crit_cosets = no_witness = 0
best = None
best_example = None
for beta,t in zip(B,R):
    if not beta[k]:
        continue
    u = t
    while True:
        desc = [j for j in I if u[:,j].sum() < 0]
        if not desc:
            break
        u = u @ S[desc[0]]
    uw = word(u)
    assert np.array_equal(u @ lam, t @ lam)
    cw = witness(uw)

    V = R @ u
    p = list(map(key, lam - V @ lam))
    inside = np.array([a != zero for a in p])
    deg = np.array([120 - omitted[a] for a in p])
    # s_a*u*h < u*h iff (a, u*h*rho)<0. Check each actual endpoint
    # s_a*u*h for all its required ascents before multiplying by Omega.
    down = ((B @ G @ u) @ hrho) < 0
    bad = ((V.sum(axis=1) @ PI.T) < 0) @ bits
    elig = down & inside[:,None] & ((bad[:,None] & hmask) == 0)
    counts = (elig & (deg[:,None] == 120)).sum(axis=0)
    assert down[:,0].sum() == len(uw)
    assert counts.min() == counts[0]
    if cw is None:
        assert counts.max() == 0
        no_witness += 1
        by_coeff[int(beta[k]), 'no witness'] += 1
        continue

    crit_cosets += 1
    n = int(counts.min())
    by_min[n].append(rt(beta))
    by_coeff[int(beta[k]), n] += 1
    all_h_counts.update(map(int, counts))
    vlens = ((V.sum(axis=1) @ B.T) < 0).sum(axis=1)
    jumps = len(uw) - vlens
    pos = elig[:,0] & (deg == 120)
    minjump = int(jumps[pos].min()) if n else 0
    rank = (n, -minjump, len(uw), rt(beta))
    if best is None or rank < best:
        c = product(cw)
        def direct(g):
            return int(np.any((R @ g) @ lam != lam, axis=1).sum())
        assert direct(u) == 119 and direct(c) == 120
        endpoints = []
        for j in np.flatnonzero(elig[:,0]):
            assert direct(V[j]) == deg[j] and jumps[j] > 0
            endpoints.append((rt(B[j]), wt(word(V[j])), int(jumps[j]), int(deg[j])))
        best = rank
        best_example = dict(beta=rt(beta), u=wt(uw), ell_x=120-len(uw),
                            c_subword=wt(cw), c_reduced=wt(word(c)),
                            degrees_x_z=(direct(u),direct(c)), J='1245678',
                            eligible_root_v_jump_degree=endpoints,
                            detector_range_over_h=(n,int(counts.max())))

assert crit_cosets + no_witness == 106
print("critical cosets, witness-free cosets, critical starts:", crit_cosets, no_witness, 1440*crit_cosets)
print("branch coefficient -> (minimum detector count or 'no witness', number of cosets):")
for m in sorted(set(a for a,b in by_coeff)):
    print(m, [(b,n) for (a,b),n in by_coeff.items() if a == m])
print("minimum -> critical roots (simple coefficients in node order 1..8):")
for n, group in sorted(by_min.items()):
    print(n, len(group), ' '.join(group))
print("actual detector count -> number of critical starts:", sorted(all_h_counts.items()))
print("least-detected example at h=e:", best_example)
```
