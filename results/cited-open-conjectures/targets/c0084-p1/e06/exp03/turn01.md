```python
from collections import Counter

A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))
N = 21  # max length of u w0(J)
identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)

def step(M, s):
    return tuple(M[i+j] - A[s][j]*M[i+s]
                 for i in (0, 3, 6) for j in range(3))

# BFS assigns exact lengths and one reduced word per distinct integral matrix.
mat = [identity]
index = {identity: 0}
word = [()]
L = [0]
R = []
desc = []
down = []
for v, M in enumerate(mat):
    row = []
    mask = 0
    for s in range(3):
        col = M[s::3]
        assert any(col) and (min(col) >= 0 or max(col) <= 0)
        descending = max(col) <= 0
        mask |= int(descending) << s
        if L[v] == N and not descending:
            row.append(-1)
            continue
        B = step(M, s)
        h = index.get(B)
        if h is None:
            h = len(mat)
            index[B] = h
            mat.append(B)
            word.append(word[v] + (s,))
            L.append(L[v] + 1)
        assert L[h] == L[v] + (1 if not descending else -1)
        row.append(h)
    R.append(row)
    desc.append(mask)
    if not v:
        down.append(())
    else:
        s = word[v][-1]
        p = row[s]
        # All one-letter deletions of word[p]+(s,), not just reduced deletions.
        D = (p,) + tuple(R[h][s] for h in down[p])
        assert len(set(D)) == L[v] and all(0 <= h < v for h in D)
        down.append(D)

def prod(seq, v=0):
    for s in seq:
        v = R[v][s]
        assert v >= 0
    return v

def ideal(seq):
    I = {0}
    for s in seq:
        I |= {R[v][s] for v in I}
    assert -1 not in I
    return I

def graph(I, top):
    up = {v: [] for v in I}
    for y in I:
        for v in down[y]:
            up[v].append(y)
    d = {v: L[v] + len(ys) for v, ys in up.items()}
    assert min(d.values()) == L[top]
    # Positivity anywhere above v, computed via covers independently of the
    # positive-neighbor test. Store an actual vertex attaining positivity.
    wit = {v: v for v in I if d[v] > L[top]}
    for y in sorted(I, reverse=True):
        if y in wit:
            for v in down[y]:
                if L[v] == L[y]-1:
                    wit.setdefault(v, wit[y])
    return up, d, wit

def text(v):
    return ''.join('abc'[s] for s in word[v]) or 'e'

def embedding(v, seq):
    pos = []
    for i in reversed(range(len(seq))):
        s = seq[i]
        if desc[v] & (1 << s):
            pos.append(i+1)
            v = R[v][s]
    assert v == 0
    return pos[::-1]

us = [u for u in range(len(mat)) if L[u] <= 15 and not desc[u] & 6]
w0 = (1, 2)*3
assert prod(w0) == prod((2, 1)*3) and L[prod(w0)] == 6
stats = {s: Counter() for s in (1, 2)}
unique_need, unique_hit = set(), set()
needed_by_depth = Counter()
best = None
best_key = None

for u in us:
    W = prod(w0, u)
    assert L[W] == L[u]+6 and desc[W] & 6 == 6
    new = ideal(word[W])
    U, D, P = graph(new, W)
    for s in (1, 2):
        c = stats[s]
        c['oriented_tops'] += 1
        other = 3-s
        w = R[W][s]
        old = ideal(word[w])
        up, d, pos = graph(old, w)
        assert L[w]+1 == L[W]
        for x in old:
            X = R[x][s]
            if desc[X] & 6 != 6:
                continue
            c['maximal_after_before_setup_filter'] += 1
            if X in old:
                continue
            c['setup_moves'] += 1
            assert X in new and L[X] == L[x]+1
            assert D[X] == d[x]+1
            assert set(U[X]) == {R[y][s] for y in up[x]}
            assert (x in pos) == (X in P)
            if d[x] != L[w]:
                c['positive_source'] += 1
                continue
            c['zero_source'] += 1
            c['zero_with_positivity_somewhere_in_old_ideal'] += bool(pos)
            if x not in pos:
                continue
            c['zero_with_positive_above'] += 1
            unique_need.add((X, W))
            needed_by_depth[L[u]] += 1
            z = pos[x]
            Z = R[z][s]
            assert D[Z] == d[z]+1 and D[Z] > L[W]
            positive = [y for y in up[x] if d[y] > L[w]]
            for y in up[x]:
                Y = R[y][s]
                assert L[Y] == L[y]+1 and desc[Y] & (1 << s)
                assert D[Y] == d[y]+1
            kept = [y for y in positive if desc[R[y][s]] & (1 << other)]
            dropped = [y for y in positive if y not in kept]
            lost = [y for y in dropped if desc[y] & (1 << other)]
            c['moves_with_any_positive_neighbor'] += bool(positive)
            c['moves_with_ineligible_positive_endpoint'] += bool(dropped)
            c['moves_losing_preexisting_other_descent'] += bool(lost)
            c['edges_losing_preexisting_other_descent'] += len(lost)
            c['moves_with_unique_eligible_positive'] += len(kept) == 1
            c['moves_with_eligible_positive_cover'] += any(L[y] == L[x]+1 for y in kept)
            if not kept:
                c['hits'] += 1
                unique_hit.add((X, W))
            key = (bool(kept), not bool(lost), len(kept),
                   -min((L[y]-L[x] for y in kept), default=0), L[W], X, W, s)
            if best_key is None or key < best_key:
                best_key = key
                best = (u, s, w, x, W, X, Z, tuple(lost), tuple(dropped))

print("minimal u by length 0..15:", [sum(L[u] == k for u in us) for k in range(16)])
for s in (1, 2):
    print("s =", 'abc'[s], dict(sorted(stats[s].items())))
print("distinct transferred pairs requiring witness / failing:", len(unique_need), len(unique_hit))
print("moves requiring witness by len(u):", sorted(needed_by_depth.items()))

if best is not None:
    u, s, w, x, W, X, Z, lost, dropped = best
    # Independent recomputation: evaluate each deleted word literally.
    I = ideal(word[u] + w0)
    adj = {v: set() for v in I}
    for v in I:
        a = word[v]
        DD = {prod(a[:i]+a[i+1:]) for i in range(len(a))}
        assert len(DD) == L[v]
        for h in DD:
            adj[h].add(v)
            adj[v].add(h)
    eligible = sorted(y for y in adj[X] if L[y] > L[X] and desc[y] & 6 == 6)
    assert len(adj[X]) == L[W] and len(adj[Z]) > L[W]
    assert (not any(len(adj[y]) > L[W] for y in eligible)) == ((X, W) in unique_hit)
    print("selected", "COUNTEREXAMPLE" if (X, W) in unique_hit else "near miss")
    print("u,s,old x,old w:", text(u), 'abc'[s], text(x), text(w))
    print("X,W,Z:", text(X), text(W), text(Z))
    print("X,Z,W lengths:", L[X], L[Z], L[W], "degrees at X,Z:", len(adj[X]), len(adj[Z]))
    print("X in Z; Z in W (1-based reduced subwords):",
          embedding(X, word[Z]), embedding(Z, word[W]))
    print("all eligible upward endpoints (word,jump,degree):",
          [(text(y), L[y]-L[X], len(adj[y])) for y in eligible])
    print("ineligible positive transfers (old,new,new degree,formerly had other descent):",
          [(text(y), text(R[y][s]), len(adj[R[y][s]]), y in lost) for y in dropped])
```
