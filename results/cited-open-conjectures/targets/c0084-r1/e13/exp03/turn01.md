```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import permutations

S, rho = "01234", "02413"
comm = {s: {S[(i-1) % 5], S[(i+1) % 5]} for i, s in enumerate(S)}
bit = {s: 1 << i for i, s in enumerate(S)}

@cache
def mul(u, s):
    # Lexicographically first reduced word: s can cross exactly the commuting suffix.
    j = insert = len(u)
    while j and u[j-1] in comm[s]:
        j -= 1
        if u[j] > s:
            insert = j
    if j and u[j-1] == s:
        return u[:j-1] + u[j:]
    return u[:insert] + s + u[insert:]

def normal(word):
    return reduce(mul, word, "")

def coset(u):
    v = mul(u, "0")
    return u, v, mul(u, "1"), mul(v, "1")

def maximal(u):
    return max(coset(u), key=len)

@cache
def parity(u):
    return parity(u[:-1]) ^ bit[u[-1]] if u else 0

@cache
def deletions(y):
    if not y:
        return ()
    u, s = y[:-1], y[-1]
    d = tuple(mul(v, s) for v in deletions(u)) + (u,)
    assert len(set(d)) == len(y)
    assert all(len(v) < len(y) and (parity(y) ^ parity(v)).bit_count() == 1 for v in d)
    return d

def embedding(x, y):
    original, positions = x, []
    for j in reversed(range(len(y))):
        v = mul(x, y[j])
        if len(v) < len(x):
            x = v
            positions.append(j + 1)
    positions.reverse()
    assert x == "" and normal("".join(y[j-1] for j in positions)) == original
    return positions

tops = defaultdict(list)
for perm in permutations(S):
    p = "".join(perm)
    tops[maximal(normal(rho + p + rho))].append(p)

onebit = [sum(1 << (a ^ (1 << k)) for k in range(5)) for a in range(32)]
by_length = defaultdict(Counter)
det_hist, class_hist, defect_hist = Counter(), Counter(), Counter()
sizes, best_key, best = [], None, None

for w in sorted(tops, key=lambda u: (len(u), u)):
    L = len(w)
    interval = {""}
    for s in w:
        interval |= {mul(u, s) for u in interval}
    V = sorted(interval, key=lambda u: (len(u), u))
    idx = {u: i for i, u in enumerate(V)}
    n = len(V)
    lens = list(map(len, V))
    M = [u == maximal(u) for u in V]
    down = [tuple(idx[v] for v in deletions(u)) for u in V]
    degree = lens.copy()
    for ds in down:
        for j in ds:
            degree[j] += 1
    assert min(degree) >= L and M[-1] and V[-1] == w
    assert 4 * sum(M) == n
    assert all(degree[i] == degree[idx[mul(u, s)]] for i, u in enumerate(V) for s in "01")

    positive = [d > L for d in degree]
    # Unrestricted positive witnesses and parity classes of maximal positive
    # witnesses propagate by covers. Detector counts use *every* deletion.
    witness = positive.copy()
    masks = [(1 << parity(u)) if M[i] and positive[i] else 0 for i, u in enumerate(V)]
    det, coverdet = [0]*n, [0]*n
    for i in reversed(range(n)):
        for j in down[i]:
            cover = lens[j] + 1 == lens[i]
            if cover:
                witness[j] |= witness[i]
                masks[j] |= masks[i]
            if M[i] and positive[i]:
                det[j] += 1
                coverdet[j] += int(cover)
    assert all(bool(masks[i]) == witness[i] for i in range(n))

    st = by_length[L]
    st.update(tops=1, permutations=len(tops[w]), vertices=n, maximal=sum(M))
    sizes.append(n)
    eligible_here = 0
    for i, x in enumerate(V):
        if not M[i]:
            continue
        defect_hist[degree[i]-L] += 1
        if positive[i]:
            continue
        st["neutral"] += 1
        if not witness[i]:
            continue
        eligible_here += 1
        st["eligible"] += 1
        nc = (masks[i] & onebit[parity(x)]).bit_count()
        assert nc or not det[i]
        class_hist[nc] += 1
        det_hist[det[i]] += 1
        st["parity_obstruction"] += int(nc == 0)
        st["counterexamples"] += int(det[i] == 0)
        st["with_cover"] += int(coverdet[i] > 0)

        key = (bool(det[i]), bool(coverdet[i]), det[i], nc, L, len(x), w, x)
        if best_key is None or key < best_key:
            above = {i}
            for h in range(i+1, n):
                if any(j in above and lens[j]+1 == lens[h] for j in down[h]):
                    above.add(h)
            zs = [h for h in above if positive[h] and M[h]]
            assert zs
            h = min(zs, key=lambda k: ((parity(x)^parity(V[k])).bit_count() == 1,
                                       lens[k], V[k]))
            z = V[h]
            def neighbors(j):
                return [(V[k], degree[k]) for k in range(j+1, n) if j in down[k]]
            nx, nz = neighbors(i), neighbors(h)
            mx = [(u, d, normal(u + x[::-1])) for u, d in nx if M[idx[u]]]
            assert len(nx)+len(x) == degree[i] and len(nz)+len(z) == degree[h]
            assert sum(d > L for u, d, t in mx) == det[i]
            best_key = key
            best = dict(pi=tops[w][0], w=w, x=x, z=z, lengths=(L,len(x),len(z)),
                        degrees=(degree[i],degree[h]), interval_size=n,
                        x_in_z=embedding(x,z), z_in_w=embedding(z,w),
                        positive_max_witnesses_by_Hamming_distance=dict(sorted(Counter(
                            (parity(x)^parity(V[k])).bit_count() for k in zs).items())),
                        maximal_up_neighbors_x_word_degree_left_reflection=mx,
                        all_up_neighbors_x=nx, all_up_neighbors_z=nz)
    st["tops_with_eligible"] += int(eligible_here > 0)

print("permutations, unique tops, interval size range:", sum(map(len,tops.values())),
      len(tops), (min(sizes),max(sizes)))
total = Counter()
for L, st in sorted(by_length.items()):
    print("length", L, dict(st))
    total.update(st)
print("totals", dict(total))
print("maximal defect histogram", sorted(defect_hist.items()))
print("eligible starts by number of one-bit classes present", sorted(class_hist.items()))
print("eligible starts by number of actual detectors", sorted(det_hist.items()))
print("strongest candidate or near miss", best)
```
