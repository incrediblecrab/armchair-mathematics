```python
from collections import Counter

A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)
S = range(3)

def right(M, s):
    return tuple(M[3*i+j] - M[3*i+s]*A[s][j] for i in S for j in S)

# BFS gives exact lengths, one reduced word, and right multiplication in the ball.
mat, word, chi, R = [E], [()], [0], [[-1]*3]
index = {E: 0}
for v, M in enumerate(mat):
    if len(word[v]) == 20:
        break
    for s in S:
        if R[v][s] != -1:
            continue
        N = right(M, s)
        y = index.get(N)
        if y is None:
            y = index[N] = len(mat)
            mat.append(N)
            word.append(word[v] + (s,))
            chi.append(chi[v] ^ (1 << s))
            R.append([-1]*3)
        assert chi[y] == chi[v] ^ (1 << s)
        R[v][s], R[y][s] = y, v

L = list(map(len, word))
def walk(v, letters):
    for s in letters:
        v = R[v][s]
        assert v >= 0
    return v

def name(v):
    return ''.join('abc'[s] for s in word[v]) or 'e'

D = [sum(1 << s for s in S if R[y][s] >= 0 and L[R[y][s]] < L[y])
     for y in range(len(mat))]
down, covers = [], []
for y, r in enumerate(word):
    # Evaluate the deleted word as a group product, even if it is not reduced.
    ds = tuple(walk(0, r[:i] + r[i+1:]) for i in range(len(r)))
    assert len(set(ds)) == L[y] and all(L[x] < L[y] for x in ds)
    assert all((chi[x] ^ chi[y]).bit_count() == 1 for x in ds)
    down.append(ds)
    covers.append(tuple(x for x in ds if L[x]+1 == L[y]))
assert 0 in down[walk(0, (0, 1, 0))]
print("ball sizes by length:", sorted(Counter(L).items()), flush=True)

for J, m in [((0, 1), 4), ((1, 2), 6)]:
    jbits = sum(1 << s for s in J)
    maximal = [(d & jbits) == jbits for d in D]
    tops = {}
    for u in range(len(mat)):
        if L[u] <= 14 and not (D[u] & jbits):
            w = walk(u, J * (m//2))
            assert maximal[w] and L[w] == L[u]+m and w not in tops
            tops[w] = u
    assert set(tops) == {w for w in range(len(mat)) if maximal[w] and L[w] <= 14+m}

    C, by_length, detector_hist, mask_hist = Counter(), Counter(), Counter(), Counter()
    best_score = best = None
    for w, u in tops.items():
        I = {0}
        for s in word[w]:
            I.update({R[v][s] for v in I})
        assert -1 not in I
        V = sorted(I, reverse=True)  # decreasing BFS index, hence nonincreasing length
        up = {v: [] for v in I}
        degree = dict.fromkeys(I, 0)
        for y in V:
            for v in down[y]:
                up[v].append(y)
                degree[v] += 1
                degree[y] += 1
        assert all(degree[y] == L[y]+len(up[y]) >= L[w] for y in V)
        assert all(R[y][s] in I and degree[R[y][s]] == degree[y] for y in V for s in J)

        mask = dict.fromkeys(I, 0)
        witness = {y: {} for y in V}
        any_positive = {y: degree[y] > L[w] for y in V}
        C['tops'] += 1
        C['tops_with_positivity'] += any(any_positive.values())
        C['largest_interval'] = max(C['largest_interval'], len(I))
        for y in V:
            if maximal[y] and degree[y] > L[w]:
                mask[y] |= 1 << chi[y]
                witness[y][chi[y]] = y
            for v in covers[y]:
                any_positive[v] |= any_positive[y]
                new = mask[y] & ~mask[v]
                mask[v] |= new
                while new:
                    bit = new & -new
                    k = bit.bit_length()-1
                    witness[v][k] = witness[y][k]
                    new ^= bit

        for x in V:
            if not maximal[x]:
                continue
            C['comparable_maximal_pairs'] += 1
            if degree[x] != L[w]:
                continue
            C['zero_starts'] += 1
            assert bool(mask[x]) == any_positive[x]
            if not mask[x]:
                continue
            C['eligible'] += 1
            by_length[L[u]] += 1
            changes = sum(1 << (chi[x] ^ (1 << s)) for s in S)
            match = mask[x] & changes
            mask_hist[match.bit_count()] += 1
            N = sorted(y for y in up[x] if maximal[y])
            P = [y for y in up[x] if degree[y] > L[w]]
            det = [y for y in N if degree[y] > L[w]]
            assert all(match & (1 << chi[y]) for y in det)
            detector_hist[len(det)] += 1
            C['parity_separated'] += int(not match)
            C['counterexamples'] += int(not det)
            C['without_detecting_cover'] += int(not any(L[y] == L[x]+1 for y in det))
            C['positive_upward_edges'] += len(P)
            C['positive_upward_maximal_edges'] += len(det)
            C['eligible_with_non_one_bit_witness'] += int(bool(mask[x] & ~changes))

            score = (not det, not match, not any(L[y] == L[x]+1 for y in det),
                     -len(det), len(P)-len(det), -L[w])
            if best_score is None or score > best_score:
                best_score = score
                best = dict(
                    u=name(u), w=name(w), x=name(x), length_w=L[w], degree_x=degree[x],
                    interval_size=len(I), parity_x=chi[x], witness_mask=mask[x],
                    witnesses={k: (name(z), degree[z]) for k,z in sorted(witness[x].items())},
                    all_upward_maximal=[(name(y), L[y], degree[y]) for y in N],
                    full_positive_upward_count=len(P))
    print("J =", ''.join('abc'[s] for s in J), flush=True)
    print("counts:", dict(C))
    print("eligible by length(u):", sorted(by_length.items()))
    print("eligible by number of matching parity classes:", sorted(mask_hist.items()))
    print("eligible by number of actual detectors:", sorted(detector_hist.items()))
    print("strongest example (neighbor entries = word,length,full degree):", best, flush=True)
```
