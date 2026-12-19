```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations

# A group element is encoded by its image of (3,2,1)/8, inside the base alcove.
# Coset points instead use scale 2. Words denote products, acting rightmost first.
A, p = (3, 2, 1), (1, 0, 0)
def simple(a, i, scale):
    x, y, z = a
    return ((scale-x, y, z), (y, x, z), (x, z, y), (x, y, -z))[i]

def vertex(a):
    translations = tuple((v+4)//8 for v in a)
    residues = tuple(v-8*b for v, b in zip(a, translations))
    assert sorted(map(abs, residues)) == [1, 2, 3]
    return tuple(2*b + (r == 3) - (r == -3)
                 for b, r in zip(translations, residues))

word = {A: ""}
queue = deque([A])
while queue:
    a = queue.popleft()
    if len(word[a]) == 21:
        continue
    for i in range(4):
        b = simple(a, i, 8)
        if b not in word:
            word[b] = str(i) + word[a]
            queue.append(b)

fiber = defaultdict(list)
for a in word:
    fiber[vertex(a)].append(a)
X = {}
for mu, F in fiber.items():
    lengths = [len(word[a]) for a in F]
    if min(lengths) <= 16:
        assert len(F) == 16 and max(lengths) == min(lengths)+5
        assert lengths.count(max(lengths)) == 1
        X[mu] = max(F, key=lambda a: len(word[a]))
W = {mu: word[a] for mu, a in X.items()}
points = sorted(X, key=lambda mu: (len(W[mu]), W[mu]))
half = {mu: next(i for i, v in enumerate(mu) if v % 2) for mu in points}

def subwords(w, seed, scale):
    S = {seed}
    for c in reversed(w):
        S |= {simple(a, int(c), scale) for a in S}
    return S

# Independent full-group degree computation: delete every single letter,
# keeping the endpoint even if the remaining word is not reduced.
@cache
def down(a):
    if a == A:
        return ()
    i = int(word[a][0])
    b = simple(a, i, 8)
    D = (b,) + tuple(simple(z, i, 8) for z in down(b))
    assert len(set(D)) == len(word[a])
    return D

Q = {mu: subwords(W[mu], p, 2) for mu in points}
def reflection(a, b):
    diff = [i for i in range(3) if a[i] != b[i]]
    if len(diff) == 1:
        i, = diff
        k2 = a[i] + b[i]
        if k2 % 2 == 0:
            return (i, i, -1, k2//2)
    if len(diff) == 2:
        i, j = diff
        for sign in (1, -1):
            k2 = b[i] - sign*a[j]
            if k2 % 2 == 0 and b[j] == sign*(a[i]-k2):
                return (i, j, sign, k2//2)
    return None

def reflect(a, r, scale):
    i, j, sign, k = r
    b = list(a)
    if i == j:
        b[i] = scale*k-a[i]
    else:
        b[i], b[j] = sign*a[j]+scale*k, sign*(a[i]-scale*k)
    return tuple(b)

adj = defaultdict(set)
up = defaultdict(list)
for a, b in combinations(points, 2):
    r = reflection(a, b)
    direct = X[a] in down(X[b])
    if r is None:
        assert not direct
        continue
    assert reflect(a, r, 2) == b and len(W[a]) < len(W[b]) and a in Q[b]
    lifts = reflect(X[a], r, 8) == X[b]
    assert lifts == direct
    movement = ("moves_axis" if half[a] != half[b] else
                "changes_value_on_same_axis" if a[half[a]] != b[half[a]]
                else "half_coordinate_unchanged")
    adj[a].add(b)
    adj[b].add(a)
    up[a].append((b, r, movement, lifts))

control = (0, -1, 0)
assert any(b == control and move == "moves_axis" and not ok
           for b, r, move, ok in up[p])
print("control max words:", W[p], W[control])

total, rows, edgecounts = Counter(), defaultdict(Counter), Counter()
examples = {}
def retain(name, score, data):
    if name not in examples or score < examples[name][0]:
        examples[name] = (score, data)

for top in points:
    if len(set(W[top])) != 4:
        continue
    L = len(W[top])
    P = Q[top]
    I = subwords(W[top], A, 8)
    assert len(I) == 16*len(P) and {vertex(g) for g in I} == P
    assert {mu for mu in points if X[mu] in I} == P
    d = {mu: 5+len(adj[mu] & P) for mu in P}
    full = {g: len(word[g]) for g in I}
    for g in I:
        for h in down(g):
            full[h] += 1
    assert all(full[g] == d[vertex(g)] >= L for g in I)

    pos = {v for v in P if d[v] > L}
    below_pos = set().union(*(Q[v] for v in pos))
    row = rows[L]
    row["tops"] += 1
    row["pairs"] += len(P)
    for a in sorted(P, key=lambda v: W[v]):
        zero = d[a] == L
        row["zero"] += zero
        U = [e for e in up[a] if e[0] in P]
        positive_edges = [e for e in U if e[0] in pos]
        for b, r, move, ok in positive_edges:
            edgecounts["all", move, ok] += 1
            if zero:
                edgecounts["zero", move, ok] += 1
        if not zero or a not in below_pos:
            continue
        row["decisive"] += 1
        eligible = [e for e in U if e[3]]
        hits = [e for e in positive_edges if e[3]]
        missed = [e for e in positive_edges if e[2] == "moves_axis" and not e[3]]
        row["with_move_fail"] += bool(missed)
        row["unique_detector"] += len(hits) == 1
        row["noncover_only"] += bool(hits) and all(len(W[e[0]]) > len(W[a])+1 for e in hits)
        row["failures"] += not hits
        row["target_failures"] += bool(missed) and not hits
        if missed:
            witness = missed[0][0]
        else:
            witness = min((v for v in pos if a in Q[v]), key=lambda v: (len(W[v]), W[v]))
        data = (top, a, witness)
        score = (L, len(eligible), len(W[a]), W[top], W[a])
        retain("shortest decisive", score, data)
        if missed:
            retain("move-but-fail with fewest surviving detectors", (len(hits),)+score, data)
        if hits and all(len(W[e[0]]) > len(W[a])+1 for e in hits):
            retain("noncover-only", score, data)
        if not hits:
            retain("counterexample", score, data)
            if missed:
                retain("target counterexample", score, data)

for L, row in sorted(rows.items()):
    total.update(row)
    print("length", L, "tops/decisive/move-fail starts/failures:",
          *(row[k] for k in ("tops", "decisive", "with_move_fail", "failures")))
print("TOTAL", dict(total))
print("positive upward quotient edges: (source, movement, fail-to-lift, lift)")
for scope in ("all", "zero"):
    for move in ("moves_axis", "changes_value_on_same_axis", "half_coordinate_unchanged"):
        print(scope, move, *(edgecounts[scope, move, ok] for ok in (False, True)))

for name, (_, (top, a, b)) in examples.items():
    P, L = Q[top], len(W[top])
    def degree(v):
        return 5+len(adj[v] & P)
    print("\nEXAMPLE:", name, "; positions in reflection labels are zero-based")
    print("w, x, positive witness: (word, twice vertex, full degree)")
    for v in (top, a, b):
        print(W[v], v, degree(v))
    print("|I_w|", 16*len(P), "length(w)", L)
    r = reflection(a, b)
    if r is not None:
        g = reflect(X[a], r, 8)
        print("witness quotient label", r, "actual r*x word", word[g], "degree", degree(b))
    print("complete eligible upwards: (word, twice vertex, label, full degree, length jump)")
    for v, r, move, ok in up[a]:
        if v in P and ok:
            print(W[v], v, r, degree(v), len(W[v])-len(W[a]))
```
