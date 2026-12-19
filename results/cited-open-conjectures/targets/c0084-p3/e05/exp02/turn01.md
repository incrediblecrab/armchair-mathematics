```python
import numpy as np

# E6: 1-2-3-4-5, with 6 attached to 3. Internally use 0-based letters.
edges = [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]
adj = [[] for _ in range(6)]
for i, j in edges:
    adj[i].append(j)
    adj[j].append(i)

# The regular weight g^{-1} rho identifies g. Reflecting this weight by
# s_i gives the state for g s_i, so R records RIGHT multiplication.
weights = [(1,) * 6]
index = {weights[0]: 0}
words = [b""]
letters = [bytes([s]) for s in range(6)]
R = np.empty((51840, 6), dtype=np.int32)
for a, p in enumerate(weights):
    for s in range(6):
        v = list(p)
        v[s] = -p[s]
        for j in adj[s]:
            v[j] += p[s]
        v = tuple(v)
        b = index.get(v)
        if b is None:
            b = len(weights)
            index[v] = b
            weights.append(v)
            words.append(words[a] + letters[s])
        R[a, s] = b

assert len(words) == 51840
L = np.array([len(u) for u in words], dtype=np.int16)
ids = np.arange(len(words), dtype=np.int32)
w0 = int(L.argmax())
assert L[w0] == 36 and np.count_nonzero(L == 36) == 1
dual = np.array([index[tuple(-v for v in p)] for p in weights], dtype=np.int32)
assert np.all(L[dual] == 36 - L) and dual[0] == w0
D = ((L[R] < L[:, None]) * (1 << np.arange(6))).sum(axis=1)

def mul(a, word):
    for s in word:
        a = R[a, s]
    return a

def label(a):
    return "".join(str(s + 1) for s in words[a]) or "e"

# Close the simple reflections under simple conjugation. The right
# endpoints x t are precisely the left endpoints (x t x^{-1}) x.
T = list(map(int, R[0]))
seen = set(T)
for t in T:
    for s in range(6):
        u = int(R[mul(R[0, s], words[t]), s])
        if u not in seen:
            seen.add(u)
            T.append(u)
assert len(T) == 36
N = np.column_stack([mul(ids, words[t]) for t in T])
for k in range(36):
    assert np.array_equal(N[N[:, k], k], ids)
assert np.array_equal((L[N] < L[:, None]).sum(axis=1), L)
up = L[N] > L[:, None]
cover = L[N] == L[:, None] + 1

def contains_braid(word, i, j):
    last, runs = -1, 0
    for s in word:
        if (s == i or s == j) and s != last:
            last = s
            runs += 1
            if runs == 3:
                return True
    return False

print("Counts are per (x,w), not repeated for smaller admissible J.")
for i, j in edges:
    w = int(mul(w0, (i, j, i)))
    assert L[w] == 33 and D[w] == (63 ^ (1 << i) ^ (1 << j))
    braid = np.fromiter((contains_braid(u, i, j) for u in words),
                        dtype=bool, count=len(words))
    inside = braid[dual]

    # Independent interval check: all subword products of a reduced word
    # for the actual top, without using longest-element duality.
    direct = ids == 0
    for s in words[w]:
        direct = direct | direct[R[:, s]]
    assert np.array_equal(inside, direct)

    degree = inside[N].sum(axis=1)
    q = degree - 33
    assert np.all(q[inside] >= 0) and q[w] == 0
    zero = inside & (q == 0)
    pos = inside & (q > 0)

    # Determine positive witnesses anywhere above a start, independently
    # of the ordinary Lookup Conjecture, by descending through ranks.
    witness = pos.copy()
    for rank in range(32, -1, -1):
        a = np.flatnonzero(inside & (L == rank))
        witness[a] |= (witness[N[a]] & cover[a]).any(axis=1)
    decisive = zero & witness

    J = D & D[w]
    eligible = (D[N] & J[:, None]) == J[:, None]
    positive_up = up & pos[N]
    surviving = positive_up & eligible
    npos = positive_up.sum(axis=1)
    nsurv = surviving.sum(axis=1)
    lost = npos - nsurv
    bad = decisive & (nsurv == 0)
    print(f"edge={i+1}-{j+1} size={inside.sum()} "
          f"defect_hist_0_to_3={np.bincount(q[inside], minlength=4).tolist()} "
          f"decisive={decisive.sum()} lose_some={(decisive & (lost > 0)).sum()} "
          f"sole={(decisive & (nsurv == 1)).sum()} "
          f"no_surviving_cover={(decisive & ~(surviving & cover).any(axis=1)).sum()} "
          f"no_unrestricted_detector={(decisive & (npos == 0)).sum()} "
          f"failures={bad.sum()}")

    if bad.any():
        x = int(np.flatnonzero(bad)[0])
    elif decisive.any() and (i, j) in [(0, 1), (1, 2), (2, 5)]:
        x = int(max(np.flatnonzero(decisive),
                    key=lambda a: (nsurv[a] == 1, lost[a], -int(L[a]))))
    else:
        continue

    print("case", "COUNTEREXAMPLE" if bad[x] else "surviving example",
          "w", label(w), "x", label(x), "d(x)", int(degree[x]),
          "J", [s + 1 for s in range(6) if J[x] & (1 << s)],
          "positive_up", int(npos[x]), "surviving", int(nsurv[x]))
    if bad[x]:
        z = x
        chain = [label(z)]
        while not pos[z]:
            z = int(N[z, np.flatnonzero(cover[z] & witness[N[z]])[0]])
            chain.append(label(z))
        print("cover chain to positive witness", chain, "d(z)", int(degree[z]))
        show = up[x] & inside[N[x]] & eligible[x]
    else:
        show = surviving[x]
    print("all eligible upward neighbors" if bad[x] else "all surviving detectors",
          "as (right reflection word, endpoint word, full degree):",
          [(label(T[k]), label(N[x, k]), int(degree[N[x, k]]))
           for k in np.flatnonzero(show)])
```
