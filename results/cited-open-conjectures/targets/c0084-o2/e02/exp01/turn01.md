```python
from collections import Counter, deque
from functools import cache
from itertools import product

# (a,b,c,d,h,k) acts on fundamental coweight coordinates by
# (R,S) -> (aR+bS+h, cR+dS+k). Products act rightmost first.
E = (1, 0, 0, 1, 0, 0)
S = {
    "0": (1, 0, -3, -1, 0, 1),  # reflection across 3R+2S=1
    "1": (-1, 0, 3, 1, 0, 0),   # short simple root
    "2": (1, 1, 0, -1, 0, 0),
}

def mul(x, y):
    a,b,c,d,h,k = x
    A,B,C,D,H,K = y
    return (a*A+b*C, a*B+b*D, c*A+d*C, c*B+d*D,
            a*H+b*K+h, c*H+d*K+k)

@cache
def value(word):
    return mul(value(word[:-1]), S[word[-1]]) if word else E

# Exact lengths and one reduced word per element, by Cayley-graph BFS.
word = {E: ""}
queue = deque([E])
while queue:
    g = queue.popleft()
    if len(word[g]) == 32:
        continue
    for i, si in S.items():
        h = mul(g, si)
        if h not in word:
            word[h] = word[g] + i
            queue.append(h)
L = {g: len(v) for g, v in word.items()}

def interval(g):
    I = {E}
    for i in word[g]:
        I |= {mul(h, S[i]) for h in I}
    return I

@cache
def down(g):
    v = word[g]
    # No reducedness filter on the word after deletion.
    D = frozenset(value(v[:i] + v[i+1:]) for i in range(len(v)))
    assert len(D) == L[g] and all(L[h] < L[g] for h in D)
    return D

w0 = value("121212")
assert w0 == (-1, 0, 0, -1, 0, 0)
W0 = interval(w0)
assert len(W0) == 12
trims = ("1", "2", "12", "21")
best_key = best_record = None

for r,s in ((1,1), (2,1), (1,2)):
    t = (1, 0, 0, 1, -r, -s)
    p = mul(t, w0)
    Ip = interval(p)
    assert L[p] == 10*r + 6*s + 6
    assert {mul(mul(a,t),b) for a,b in product(W0, repeat=2)} <= Ip

    Np = {g: set() for g in Ip}
    for g in Ip:
        assert down(g) <= Ip
        for h in down(g):
            Np[g].add(h)
            Np[h].add(g)
    qp = {g: len(Np[g]) - L[p] for g in Ip}
    stats, hist, lengths = Counter(), Counter(), Counter()
    seen, grid = set(), []
    for u,v in product(trims, repeat=2):
        w = mul(mul(value(u), p), value(v))
        if L[w] != L[p] - len(u) - len(v):
            grid.append((u,v,"length filter"))
            continue
        assert w not in seen
        seen.add(w)
        I = interval(w)
        assert I <= Ip
        q = {g: qp[g] + L[p] - L[w] - len(Np[g] - I) for g in I}

        # Direct degree count in I, independent of the trim subtraction.
        degree = {g: L[g] for g in I}
        for g in I:
            for h in down(g):
                degree[h] += 1
        assert all(q[g] == degree[g] - L[w] >= 0 for g in I)

        P = {g for g in I if q[g] > 0}
        marks = Counter(h for z in P for h in down(z))

        # next_step records a saturated chain to a positive vertex.
        next_step = dict.fromkeys(P)
        for z in sorted(I, key=lambda g: (-L[g], word[g])):
            if z in next_step:
                for h in down(z):
                    if L[h] + 1 == L[z]:
                        next_step.setdefault(h, z)
        eligible = set(next_step) - P
        assert set(marks) - P <= eligible
        counts = Counter(marks[h] for h in eligible)
        hist.update(counts)
        lengths[L[w]] += 1
        stats.update(tops=1, vertices=len(I), zero=len(I)-len(P),
                     positive=len(P), tops_with_positive=int(bool(P)),
                     eligible=len(eligible), tops_with_eligible=int(bool(eligible)),
                     failures=counts[0])
        grid.append((u,v,len(eligible),min(counts, default=None)))

        if eligible:
            x = min(eligible, key=lambda g: (marks[g], L[g], word[g]))
            key = (marks[x], L[w], L[x], word[w], word[x])
            if best_key is None or key < best_key:
                best_key = key
                chain = [x]
                while next_step[chain[-1]] is not None:
                    chain.append(next_step[chain[-1]])
                up = sorted((g for g in Np[x] & I if L[g] > L[x]),
                            key=lambda g: (L[g], word[g]))
                assert sum(q[g] > 0 for g in up) == marks[x]
                best_record = dict(
                    parameter=(r,s), u=u, v=v, p=word[p], w=word[w],
                    top_length=L[w], x=word[x] or "e", degree_x=degree[x],
                    positive_upward_neighbors=marks[x],
                    cover_chain_word_degree=[(word[g] or "e",degree[g]) for g in chain],
                    all_upward_neighbors_word_degree=[(word[g],degree[g]) for g in up])

    print("lambda", (r,s), "p length", L[p], "|I_p|", len(Ip))
    print("trim length frequencies", dict(sorted(lengths.items())), "totals", dict(stats))
    print("positive-neighbor histogram among eligible zeros", dict(sorted(hist.items())))
    print("(u,v,eligible zeros,minimum positive neighbors)", grid)

print("Best eligible zero (a witness only if positive_upward_neighbors=0):", best_record)
```
