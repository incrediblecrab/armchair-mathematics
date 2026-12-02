```python
from collections import Counter, defaultdict
from functools import cache

# Matrices are tuples of columns in the ordered simple-root basis a,b,c.
C = ((2,-1,-2), (-1,2,-1), (-2,-1,2))
E = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))
S = tuple(tuple(tuple(E[j][k] - int(k == i)*C[i][j] for k in range(3))
                for j in range(3)) for i in range(3))

def act(A, v):
    return tuple(v[0]*A[0][i] + v[1]*A[1][i] + v[2]*A[2][i] for i in range(3))

def mul(A, B):
    return tuple(act(A, v) for v in B)

def prod(letters):
    A = E
    for j in letters:
        A = mul(A, S[j])
    return A

def pos(v):
    assert any(v) and (min(v) >= 0 or max(v) <= 0)
    return min(v) >= 0

def maximal(A):
    return not pos(A[0]) and not pos(A[1])

mat, word, idx, right = [E], [()], {E: 0}, []
for i, A in enumerate(mat):
    if len(word[i]) == 14:
        break
    row = []
    for j in range(3):
        B = mul(A, S[j])
        if B not in idx:
            idx[B] = len(mat)
            mat.append(B)
            word.append(word[i] + (j,))
        row.append(idx[B])
    right.append(row)

def name(i):
    return ''.join('abc'[j] for j in word[i]) or 'e'

def eval_id(letters):
    i = 0
    for j in letters:
        i = right[i][j]
    return i

@cache
def ideal(w):
    I = {0}
    for j in word[w]:
        I |= {right[v][j] for v in I}
    return I

@cache
def down(v):
    p = word[v]
    D = tuple(eval_id(p[:k] + p[k+1:]) for k in range(len(p)))
    assert len(set(D)) == len(p) and all(len(word[y]) < len(p) for y in D)
    return D

@cache
def graph(w):
    I = ideal(w)
    d = {v: len(word[v]) for v in I}
    up = defaultdict(list)
    for v in I:
        for y in down(v):
            d[y] += 1
            up[y].append(v)
    assert min(d.values()) == len(word[w])
    return d, up

tops = [i for i,A in enumerate(mat) if maximal(A)]
starts = [i for i in tops if len(word[i]) <= 7]
small = [i for i,p in enumerate(word) if len(p) <= 4]
inv = {i: prod(word[i][::-1]) for i in set(small + starts)}
standards = {frozenset((E[0],E[1])), frozenset((E[1],E[2]))}
groups = {}
for i,j in ((0,1),(1,2)):
    for g in small:
        G = mat[g]
        roots = (G[i],G[j])
        if not all(map(pos, roots)):
            continue
        key = frozenset(roots)
        if key in standards or key in groups:
            continue
        R, S1 = (mul(mul(G,S[k]),inv[g]) for k in (i,j))
        assert mul(mul(R,S1),R) == mul(mul(S1,R),S1)
        groups[key] = (name(g), 'abc'[i]+'abc'[j], roots, R, S1)

print("ball, nonstandard groups by source, starts, tops:",
      len(mat), dict(Counter(h[1] for h in groups.values())), len(starts), len(tops))
print("start words:", [name(x) for x in starts])
loss = Counter()
pairs = []
for g, source, roots, R, S1 in groups.values():
    for x in starts:
        X = mat[x]
        if not all(pos(act(inv[x],v)) for v in roots):
            continue
        U, V = mul(R,X), mul(S1,X)
        hidden = (not maximal(U), not maximal(V))
        loss[(source, sum(hidden))] += 1
        if all(hidden):
            P, Q = mul(R,V), mul(S1,U)
            Z = mul(R,Q)
            assert Z == mul(S1,P)
            pairs.append((g,source,R,S1,x,U,V,P,Q,Z))
print("coset minima by (source, number of ineligible endpoints):", sorted(loss.items()))

stats = Counter()
base_defects = Counter()
eligible_counts = Counter()
best = None
best_key = None
for g,source,R,S1,x,U,V,P,Q,Z in pairs:
    p,q,z = (idx.get(B,-1) for B in (P,Q,Z))
    if min(p,q) < 0:
        continue
    stats["pairs_with_second_layer_in_ball"] += 1
    common = [w for w in tops if p in ideal(w) and q in ideal(w)]
    stats["pairs_with_common_top"] += bool(common)
    stats["common_top_triples"] += len(common)
    for w in common:
        I = ideal(w)
        if z in I:
            continue
        u,v = idx[U],idx[V]
        assert {x,u,v,p,q} <= I and len({x,u,v,p,q}) == 5
        stats["five_point_triples"] += 1
        d,up = graph(w)
        L = len(word[w])
        assert u in up[x] and v in up[x]
        eligible = sorted(y for y in up[x] if maximal(mat[y]))
        rescuers = [y for y in eligible if d[y] > L]
        base_defects[d[x]-L] += 1
        if d[x] == L:
            assert min(d[u],d[v]) > L
            eligible_counts[len(rescuers)] += 1
        key = (d[x]-L, len(rescuers), L, len(word[x]))
        if best_key is None or key < best_key:
            best_key = key
            best = dict(conjugator=g, source=source, r=name(idx[R]), s=name(idx[S1]),
                        x=name(x), w=name(w), L=L, ideal_size=len(I), d_x=d[x],
                        rx=(name(u),d[u]), sx=(name(v),d[v]), rsx=name(p), srx=name(q),
                        rsrx=(name(z) if z != -1 else "outside length-14 ball"),
                        eligible=[(name(y),len(word[y]),d[y]) for y in eligible])
print("jointly hidden pairs:", len(pairs))
print("top-filter counts:", dict(stats))
print("five-point base-defect histogram:", dict(sorted(base_defects.items())))
print("zero-base triples by number of eligible defective neighbors:",
      dict(sorted(eligible_counts.items())))
print("best surviving triple:", best)
```
