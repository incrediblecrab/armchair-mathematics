```python
from collections import Counter, defaultdict
from functools import cache

# B3 as signed permutations: m_ab=3, m_bc=4, m_ac=2.
def compose(p, t):
    return tuple(p[abs(i)-1] * (1 if i > 0 else -1) for i in t)

e = (1, 2, 3)
gens = dict(a=(2, 1, 3), b=(1, 3, 2), c=(1, 2, -3))
group, index, words = [e], {e: 0}, [""]
for i, p in enumerate(group):
    for h, g in gens.items():
        v = compose(p, g)
        if v not in index:
            index[v] = len(group)
            group.append(v)
            words.append(words[i] + h)
N = len(group)
assert N == 48
M = [[index[compose(p, t)] for t in group] for p in group]
G = {h: index[g] for h, g in gens.items()}
inv = [row.index(0) for row in M]
T = {M[M[p][g]][inv[p]] for p in range(N) for g in G.values()}
assert len(T) == 9

# A one-s normal form p s t has integer ID N + N*p + t.
def glue(p, t):
    return N + N*p + t

def step(v, h):
    if h == "s":
        assert v < N
        return glue(v, 0)
    if v < N:
        return M[v][G[h]]
    p, t = divmod(v-N, N)
    return glue(p, M[t][G[h]])

@cache
def value(word):
    v = 0
    for h in word:
        v = step(v, h)
    return v

@cache
def spelling(v):
    if v < N:
        return words[v]
    p, t = divmod(v-N, N)
    return words[p] + "s" + words[t]

def length(v):
    return len(spelling(v))

def ideal(word):
    I = {0}
    for h in word:
        I |= {step(v, h) for v in I}
    return I

@cache
def down(v):
    word = spelling(v)
    # Strong exchange: retain every deletion product, even nonreduced ones.
    D = {value(word[:i] + word[i+1:]) for i in range(len(word))}
    assert len(D) == len(word) and all(length(y) < len(word) for y in D)
    return D

def embedding(v, word):
    paths = {0: ()}
    for i, h in enumerate(word, 1):
        for y, path in list(paths.items()):
            z = step(y, h)
            if length(z) == len(path)+1 and z not in paths:
                paths[z] = path + (i,)
    return paths[v]

I = [ideal(word) for word in words]
F = [{M[h][v] for h in T} for v in range(N)]
qfin = [{v: len(F[v] & I[b])-length(b) for v in I[b]} for b in range(N)]
A, u = value("bcabcab"), value("bcab")
assert (length(A), length(u), len(I[A]), qfin[A][u]) == (7, 4, 36, 1)

# For each protected z=u s r, omit the adjacent source ur.
eligible = [{M[p][t] for p in I[u] for t in I[r]} - {M[u][r]}
            for r in range(N)]
tot, factor_hist, clean_K_hist, full_hist = Counter(), Counter(), Counter(), Counter()
by_B_length = defaultdict(Counter)
best_key = best = hit = None

for B in range(N):
    topword = "bcabcabs" + words[B]
    w, L = glue(A, B), len(topword)
    assert value(topword) == w and L == length(w)
    fac = defaultdict(list)
    for p in I[A]:
        for t in I[B]:
            fac[M[p][t]].append(glue(p, t))
    K = set(fac)
    V = ideal(topword)
    assert V == K | {y for ys in fac.values() for y in ys}

    # Independent full graph degrees, using deletions from the upper endpoint.
    up = {v: set() for v in V}
    for v in V:
        for y in down(v):
            up[y].add(v)
    deg = {v: len(down(v)) + len(up[v]) for v in V}
    assert min(deg.values()) >= L
    for x in K:
        assert deg[x] == len(F[x] & K) + len(fac[x])
        assert up[x] - K == set(fac[x])
    for p in I[A]:
        for t in I[B]:
            assert deg[glue(p,t)]-L == qfin[A][p] + qfin[B][t]

    # Propagate positive witnesses along covers only; detectors use all edges.
    above = {v: v for v in V if deg[v] > L}
    for v in sorted(V, key=length, reverse=True):
        if v in above:
            for y in down(v):
                if length(y)+1 == length(v):
                    above.setdefault(y, above[v])

    def certificate(x, z):
        return dict(B=words[B] or "e", w=topword, L=L, interval=len(V),
                    x=spelling(x) or "e", dx=deg[x], z=spelling(z), dz=deg[z],
                    x_in_z=embedding(x, spelling(z)), z_in_w=embedding(z, topword),
                    upward_degrees=sorted((spelling(y), deg[y]) for y in up[x]))

    tot["tops"] += 1
    tot["interval_vertices_with_multiplicity"] += len(V)
    for x in above:
        if deg[x] == L:
            n = sum(deg[y] > L for y in up[x])
            full_hist[n] += 1
            if n == 0 and hit is None:
                hit = certificate(x, above[x])

    protected = defaultdict(list)
    for r in I[B]:
        z = glue(u, r)
        assert deg[z] == L + 1 + qfin[B][r] and deg[z] > L
        for x in eligible[r]:
            assert x in above and z not in up[x]
            protected[x].append(r)

    row = by_B_length[length(B)]
    row["tops"] += 1
    tot["eligible_Bx"] += len(protected)
    tot["eligible_Brx"] += sum(map(len, protected.values()))
    has_zero = has_clean = False
    for x, rs in protected.items():
        if deg[x] != L:
            continue
        has_zero = True
        f = sum(deg[y] > L for y in fac[x])
        k = sum(deg[y] > L for y in up[x] & K)
        factor_hist[f] += 1
        row["zero_Bx"] += 1
        tot["zero_Brx"] += len(rs)
        if f == 0:
            has_clean = True
            clean_K_hist[k] += 1
            row["factor_clean_Bx"] += 1
            tot["factor_clean_Brx"] += len(rs)
        key = (f != 0, f+k, f, L, length(x), x)
        if best_key is None or key < best_key:
            r = min(rs, key=lambda t: (length(t), t))
            best_key = key
            best = dict(factor_detectors=f, K_detectors=k, r=words[r] or "e",
                        **certificate(x, glue(u, r)))
    tot["tops_with_protected_zero"] += has_zero
    tot["tops_with_factor_clean_zero"] += has_clean

print("counts:", dict(tot))
print("protected zero (B,x) by positive factorization-neighbor count:", sorted(factor_hist.items()))
print("factor-clean (B,x) by positive upward K-neighbor count:", sorted(clean_K_hist.items()))
print("by length(B):", [(l, dict(v)) for l, v in sorted(by_B_length.items())])
print("all zero (B,x) with any positive above, by positive upward neighbor count:", sorted(full_hist.items()))
print("closest protected example:", best)
print("counterexample:", hit)
```
