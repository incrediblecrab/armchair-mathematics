```python
from collections import Counter, deque
from functools import cache
from itertools import combinations

# Coordinates are multiplied by 8. A is regular; P has stabilizer W_J.
A, P = (3, 2, 1), (4, 0, 0)
J, longest = {0, 2, 3}, (0, 2, 3, 2, 3)

def s(i, v):
    a, b, c = v
    return ((8-a, b, c), (b, a, c), (a, c, b), (a, b, -c))[i]

def act(word, v):
    for i in reversed(word):
        v = s(i, v)
    return v

@cache
def length(v):
    # Number of affine mirrors separating A and v, for a regular v.
    return (sum(abs((2*a)//8) for a in v)
            + sum(abs((a-b)//8) + abs((a+b)//8) for a, b in combinations(v, 2)))

@cache
def frame(v):
    # Recover the signed permutation and translation from gA=v.
    out = []
    for c in v:
        r = (c+4) % 8 - 4
        assert 1 <= abs(r) <= 3
        out.append((3-abs(r), 1 if r > 0 else -1, c-r))
    assert len({k for k, _, _ in out}) == 3
    return tuple(out)

@cache
def project(v):
    return tuple(e*P[k]+b for k, e, b in frame(v))

@cache
def desc(v):
    inv = [None]*3
    for i, (k, e, b) in enumerate(frame(v)):
        inv[k] = e*(A[i]-b)
    a, b, c = inv
    return frozenset(i for i, flag in enumerate((a > 4, a < b, b < c, c < 0)) if flag)

@cache
def peel(v):
    for i in range(4):
        b = s(i, v)
        if length(b) < length(v):
            return i, b
    raise AssertionError(v)

@cache
def reduced(v):
    if v == A:
        return ()
    i, b = peel(v)
    return (i,) + reduced(b)

@cache
def downward(v):
    # Delete each single letter, without discarding nonreduced products.
    if v == A:
        return ()
    i, b = peel(v)
    out = (b,) + tuple(s(i, z) for z in downward(b))
    assert len(set(out)) == length(v) and all(length(z) < length(v) for z in out)
    return out

def digits(word):
    return ''.join(map(str, word)) or 'e'

word, lower, queue = {P: ()}, {P: {P}}, deque([P])
while queue:
    p = queue.popleft()
    if len(word[p]) == 14:
        continue
    for i in range(4):
        r = s(i, p)
        if r not in word:
            word[r] = (i,) + word[p]
            lower[r] = lower[p] | {s(i, b) for b in lower[p]}
            queue.append(r)

C = {p: act(u + longest, A) for p, u in word.items()}
assert all(project(c) == p and J <= desc(c) and length(c) == len(word[p])+5
           for p, c in C.items())

# t=(i,j,e,b). If i=j, X_i -> b-X_i.
# Otherwise its mirror is X_i-e*X_j=b. In both cases b is divisible by 8.
def mirror(p, r):
    diff = [i for i in range(3) if p[i] != r[i]]
    if len(diff) == 1:
        i = diff[0]
        b = p[i]+r[i]
        if b % 8 == 0:
            return i, i, -1, b
    if len(diff) == 2:
        i, j = diff
        for e in (-1, 1):
            b = r[i]-e*p[j]
            if b % 8 == 0 and r[j] == e*(p[i]-b):
                return i, j, e, b

def reflect(t, p):
    i, j, e, b = t
    r = list(p)
    if i == j:
        r[i] = b-p[i]
    else:
        r[i], r[j] = e*p[j]+b, e*(p[i]-b)
    return tuple(r)

adj = {p: {} for p in word}
for p, r in combinations(word, 2):
    t = mirror(p, r)
    if t is None:
        continue
    for a, b in ((p, r), (r, p)):
        v = reflect(t, C[a])
        maximal = J <= desc(v)
        up = length(v) > length(C[a])
        assert project(v) == b and maximal == (v == C[b])
        assert up == (len(word[b]) > len(word[a]))
        adj[a][b] = (t, v, up, maximal)

tot, slices, detectors, perlen = Counter(), Counter(), Counter(), {}
best, bestslice = None, None
for top, u in word.items():
    I, w = lower[top], u + longest
    L = len(w)
    d = {p: 5+sum(r in I for r in adj[p]) for p in I}
    assert d[top] == L and min(d.values()) >= L
    pos = {p for p in I if d[p] > L}

    # Independent full-group audit: no orbit-degree or maximality formula here.
    flags = {A}
    for i in reversed(w):
        flags |= {s(i, v) for v in flags}
    assert len(flags) == 16*len(I)
    actual_up = {C[p]: set() for p in I}
    fd = {v: len(downward(v)) for v in flags}
    for v in flags:
        for b in downward(v):
            fd[b] += 1
            if b in actual_up:
                actual_up[b].add(v)
    assert all(fd[v] == d[project(v)] for v in flags)

    row = perlen.setdefault(len(u), Counter())
    row['tops'] += 1
    tot['tops'] += 1
    tot['pairs'] += len(I)
    for p in sorted(I):
        up = [(r, t, v, m) for r, (t, v, h, m) in adj[p].items() if h and r in I]
        assert {v for r, t, v, m in up} == actual_up[C[p]]
        det = [edge for edge in up if edge[3] and edge[0] in pos]
        above = sorted(r for r in pos if p in lower[r])
        zero = d[p] == L
        if zero:
            tot['zero'] += 1
            row['zero'] += 1
            if above:
                tot['zero_with_positive_above'] += 1
                row['positive_above'] += 1
                detectors[len(det)] += 1
                if not det:
                    tot['counterexamples'] += 1

        # A five-point slice must project injectively: otherwise its size
        # is a multiple of the nontrivial point stabilizer inside S_3.
        # Its two present upward mirrors at the minimum determine it uniquely.
        short = [edge for edge in up if edge[1][0] != edge[1][1]]
        found = []
        for (r, t, v, m), (b, h, z, n) in combinations(short, 2):
            if t[:2] == h[:2]:
                continue
            th, ht, tht = reflect(t, b), reflect(h, r), reflect(t, reflect(h, r))
            if th not in I or ht not in I or tht in I:
                continue
            assert len({p, r, b, th, ht, tht}) == 6
            assert length(reflect(t, reflect(h, v))) > length(C[p])
            keep = int(m)+int(n)
            found.append((keep, t, h, r, b, th, ht, tht))
            slices['all_minimum_five'] += 1
            if zero:
                assert d[r] > L and d[b] > L
                slices['zero_five_keep_'+str(keep)] += 1

        if found:
            f = min(found)
            key = (not zero, f[0], L, u, p)
            if bestslice is None or key < bestslice[0]:
                bestslice = (key, dict(w=digits(w), x=digits(word[p]+longest),
                    L=L, dx=d[p], P8=p, mirrors=f[1:3], neighbors=f[3:5],
                    neighbor_degrees=[d[r] for r in f[3:5]],
                    actual_neighbor_words=[digits(reduced(reflect(t,C[p]))) for t in f[1:3]],
                    actual_neighbor_descents=[sorted(desc(reflect(t,C[p]))) for t in f[1:3]],
                    level_two=f[5:7], missing=f[7]))
            if zero:
                slices['zero_starts_with_five'] += 1
                if f[0] == 0:
                    slices['zero_starts_with_both_rejected'] += 1
                    row['both_rejected'] += 1

        if zero and above:
            key = (bool(det), min((f[0] for f in found), default=3), len(det), L, u, p)
            if best is None or key < best[0]:
                best = (key, dict(w=digits(w), x=digits(word[p]+longest), L=L,
                    dx=d[p], maximal_positive_witness=digits(word[above[0]]+longest),
                    witness_degree=d[above[0]],
                    positive_actual_up=[(digits(reduced(v)), t, d[r], sorted(desc(v)))
                                        for r, t, v, m in up if r in pos],
                    all_maximal_actual_up=[(digits(reduced(v)), d[r])
                                           for r, t, v, m in up if m]))

print("Totals:", dict(tot))
print("A2 slices (occurrences unless labeled starts):", dict(slices))
print("Zero starts with positivity above, by number of actual maximal detectors:", sorted(detectors.items()))
print("By minimal top length (length,tops,zero,positive_above,both_rejected):",
      [(k, r['tops'], r['zero'], r['positive_above'], r['both_rejected'])
       for k, r in sorted(perlen.items())])
print("Most obstructed minimum five-slice:", bestslice and bestslice[1])
print("Counterexample if one exists, otherwise closest zero start:", best and best[1])
```
