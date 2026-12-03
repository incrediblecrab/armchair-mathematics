```python
from collections import Counter
from functools import cache
from itertools import product

S = "pqab"
A = ((2,-1,-1,0), (-1,2,0,-1), (-2,0,2,-2), (0,-2,-2,2))
E = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
mat, index, length, desc, moves = [E], {E: 0}, [0], [0], [[-1]*4]

def step(g, s):
    h = moves[g][s]
    if h != -1:
        return h
    C = mat[g]
    v = C[s]
    D = tuple(c if a == 0 else tuple(u-a*b for u,b in zip(c,v))
              for c,a in zip(C,A[s]))
    n = length[g] + (-1 if desc[g] & (1 << s) else 1)
    h = index.get(D)
    if h is None:
        h = index[D] = len(mat)
        mat.append(D)
        assert all(min(c) >= 0 or max(c) <= 0 for c in D)
        desc.append(sum(1 << j for j,c in enumerate(D) if sum(c) < 0))
        length.append(n)
        moves.append([-1]*4)
    assert length[h] == n
    moves[g][s], moves[h][s] = h, g
    return h

def walk(word):
    g = 0
    for c in word:
        g = step(g, S.index(c))
    return g

def last(g):
    return (desc[g] & -desc[g]).bit_length()-1

@cache
def red(g):
    if not g:
        return ""
    s = last(g)
    return red(step(g,s)) + S[s]

@cache
def lower(g):
    if not g:
        return ()
    s = last(g)
    h = step(g,s)
    # Delete the last letter, or delete in h and multiply the result by s.
    out = (h,) + tuple(step(u,s) for u in lower(h))
    assert len(set(out)) == length[g] and all(length[u] < length[g] for u in out)
    return out

def embedding(g, word):
    keep = []
    for i in reversed(range(len(word))):
        s = S.index(word[i])
        if desc[g] & (1 << s):
            keep.append(i+1)
            g = step(g,s)
    assert g == 0
    return keep[::-1]

F = "a pa qpa apa aqpa paqpa apaqpa".split()
swap = str.maketrans("pqab","qpba")
factors = (F, [v.translate(swap) for v in F])
for family in factors:
    assert len({walk(v) for v in family}) == 7
    assert all(length[walk(v)] == len(v) and not(desc[walk(v)] & 3) for v in family)

stats = {k: Counter() for k in (2,3)}
tops = {}
for k,r in stats.items():
    for first in (0,1):
        for parts in product(*(factors[(first+i)%2] for i in range(k))):
            word = "".join(parts) + "pqp"
            r["raw"] += 1
            if len(word) > 15:
                continue
            r["within_bound"] += 1
            w = walk(word)
            if length[w] != len(word):
                continue
            r["additive"] += 1
            assert desc[w] & 3 == 3
            if w in tops:
                assert tops[w][0] == k
            else:
                tops[w] = k,word

patterns, eligible_counts = Counter(), Counter()
maskname = ("neither","p","q","pq")
best, example = None, None
for w,(k,word) in sorted(tops.items(), key=lambda item:(length[item[0]],item[1])):
    L, r = len(word), stats[k]
    I = {0}
    for c in word:
        s = S.index(c)
        I |= {step(g,s) for g in I}
    deg = {g:length[g] for g in I}
    for y in I:
        for x in lower(y):
            deg[x] += 1
    assert min(deg.values()) >= L and deg[w] == L
    assert all(deg[step(g,s)] == deg[g] for g in I for s in (0,1))

    positive = {g for g in I if deg[g] > L}
    witness = {g:g for g in positive}
    for y in sorted(I, key=length.__getitem__, reverse=True):
        if y in witness:
            for x in lower(y):
                if length[x]+1 == length[y]:
                    witness.setdefault(x,witness[y])

    bases = [g for g in I if desc[g] & 3 == 3]
    assert 6*len(bases) == len(I)
    zero = [g for g in bases if deg[g] == L]
    hits = {g:[0]*4 for g in zero if g in witness}
    for y in positive:
        for x in lower(y):
            if x in hits:
                hits[x][desc[y] & 3] += 1

    r.update(tops=1, bases=len(bases), zero=len(zero), decisive=len(hits),
             tops_with_positive=int(bool(positive)))
    for x,c in hits.items():
        patterns[tuple(maskname[j] for j in range(4) if c[j])] += 1
        eligible_counts[c[3]] += 1
        r["no_ordinary"] += not any(c)
        r["no_eligible"] += not c[3]
        r["both_singletons"] += bool(c[1] and c[2])
        score = (bool(c[3]), not(c[1] and c[2]), not any(c[:3]),
                 c[3], L, length[x], word, red(x))
        if best is None or score < best:
            best = score
            z = witness[x]
            up = sorted((y for y in I if x in lower(y)), key=lambda y:(length[y],red(y)))
            assert len(up) + length[x] == deg[x]
            assert [sum(deg[y]>L and desc[y]&3 == j for y in up) for j in range(4)] == c
            def entry(y):
                v = red(y)
                i, = [i+1 for i in range(len(v)) if walk(v[:i]+v[i+1:]) == x]
                return (v, deg[y], maskname[desc[y]&3], i)
            example = dict(
                w=word, length_w=L, interval_size=len(I), x=red(x), degree_x=deg[x],
                z=red(z), degree_z=deg[z], x_positions_in_z=embedding(x,red(z)),
                z_positions_in_w=embedding(z,word),
                eligible_up=[entry(y) for y in up if desc[y]&3 == 3],
                positive_up=[entry(y) for y in up if deg[y]>L])

keys = ("raw","within_bound","additive","tops","tops_with_positive","bases",
        "zero","decisive","both_singletons","no_ordinary","no_eligible")
for k,r in stats.items():
    print("k =",k,{key:r[key] for key in keys})
print("Positive-neighbor mask sets among decisive pairs:",dict(patterns))
print("Number of positive eligible neighbors, histogram:",dict(sorted(eligible_counts.items())))
print("Example (neighbor entries: reduced word, degree, retained mask, 1-based deletion yielding x):")
print(example)
```
