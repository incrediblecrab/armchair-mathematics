```python
from collections import Counter
from functools import cache

# Coordinates are <w^{-1}rho, alpha_i^vee>, with rho strictly dominant
# and all four initial pairings equal to 1. Its stabilizer is trivial.
def step(p, s):
    a, b, c, d = p
    if s == 0:
        return -a, b+a, c+a, d+a
    if s == 1:
        return a+b, -b, c+b, d+b
    if s == 2:
        return a+c, b+c, -c, d
    return a+d, b+d, c, -d

P = [(1, 1, 1, 1)]
ids = {P[0]: 0}
length = [0]
right = [[-1]*4]

def mul(u, s):
    v = right[u][s]
    if v != -1:
        return v
    p = P[u]
    q = step(p, s)
    v = ids.get(q)
    n = length[u] + (1 if p[s] > 0 else -1)
    if v is None:
        v = len(P)
        ids[q] = v
        P.append(q)
        length.append(n)
        right.append([-1]*4)
    assert length[v] == n
    right[u][s] = v
    right[v][s] = u
    return v

def descent(u):
    return next(s for s, k in enumerate(P[u]) if k < 0)

def jmask(u):
    return int(P[u][2] < 0) + 2*int(P[u][3] < 0)

@cache
def word(u):
    if u == 0:
        return ()
    s = descent(u)
    return word(mul(u, s)) + (s,)

@cache
def down(u):
    if u == 0:
        return ()
    s = descent(u)
    p = mul(u, s)
    # Delete the last letter, or delete an earlier letter and append s.
    D = (p,) + tuple(mul(v, s) for v in down(p))
    assert len(set(D)) == length[u] and all(length[v] < length[u] for v in D)
    return D

def name(u):
    return ''.join('abcd'[s] for s in word(u)) or 'e'

# At each exact block count, only the least expanded cost of a prefix
# matters for its possible continuations. Test the final h before merging.
front = {0: ''}
tops = {}
for k in range(1, 13):
    nxt = {}
    for u, prefix in front.items():
        for symbol, letters in [('a', (0,)), ('b', (1,)), ('h', (2, 3))]:
            spelling = prefix + symbol
            if k + spelling.count('h') > 18:
                continue
            v = u
            for s in letters:
                v = mul(v, s)
            if symbol == 'h' and jmask(v) == 3:
                tops.setdefault(v, spelling)
            if v not in nxt or spelling.count('h') < nxt[v].count('h'):
                nxt[v] = spelling
    front = nxt
print('Distinct maximal tops by ambient length:',
      sorted(Counter(length[w] for w in tops).items()), flush=True)

def graph(w):
    I = {0}
    for s in word(w):
        I |= {mul(u, s) for u in I}
    deg = {u: length[u] for u in I}
    up = {u: [] for u in I if P[u][2] == P[u][3] and jmask(u) == 3}
    for v in I:
        for u in down(v):
            deg[u] += 1
            if u in up:
                up[u].append(v)
    L = length[w]
    assert w in up and deg[w] == L and min(deg.values()) == L
    # Propagate an actual positive witness downwards in the FULL ideal.
    above = {u: u for u in I if deg[u] > L}
    for v in sorted(I, key=length.__getitem__, reverse=True):
        if v in above:
            for u in down(v):
                above.setdefault(u, above[v])
    return I, deg, up, above

def walk(p, letters):
    for s in letters:
        p = step(p, s)
    return p

def embedding(u, v):
    pos = []
    letters = word(v)
    for i in reversed(range(len(letters))):
        s = letters[i]
        if P[u][s] < 0:
            pos.append(i+1)
            u = mul(u, s)
    assert u == 0
    return pos[::-1]

def deletion(x, y):
    letters = word(y)
    return next(i+1 for i in range(len(letters))
                if walk(P[0], letters[:i]+letters[i+1:]) == P[x])

def certificate(w, x, z):
    I, deg, up, above = graph(w)
    # Independent degree check: the union of inversion reflections over I
    # contains every edge label. Canonical words have canonical prefixes,
    # so their final-letter conjugates suffice to enumerate this union.
    labels = set()
    for v in I - {0}:
        p = mul(v, descent(v))
        labels.add(walk(P[v], reversed(word(p))))
    def direct(u):
        return {v for t in labels if (v := ids.get(walk(t, word(u)))) in I}
    nx = direct(x)
    assert len(nx) == deg[x] and {v for v in nx if length[v] > length[x]} == set(up[x])
    eligible = sorted((v for v in up[x] if jmask(v) == 3), key=lambda v: (length[v], name(v)))
    for v in set(eligible) | {z}:
        assert len(direct(v)) == deg[v]
    print('w, block spelling, length, ideal size, distinct reflection labels:',
          name(w), tops[w], length[w], len(I), len(labels))
    print('x, length, full degree:', name(x), length[x], deg[x])
    print('z, length, full degree, x positions in z, z positions in w:',
          name(z), length[z], deg[z], embedding(x,z), embedding(z,w))
    print('z deletion position giving x (None if not a neighbor):',
          deletion(x,z) if z in nx else None)
    print('All eligible upward endpoints (word, full degree, deletion position giving x):',
          [(name(v), deg[v], deletion(x,v)) for v in eligible])
    print('Positive ineligible upward endpoints (word, full degree, retained J descents):',
          sorted((name(v), deg[v], ('-', 'c', 'd', 'cd')[jmask(v)])
                 for v in up[x] if deg[v] > length[w] and jmask(v) != 3))

tot = Counter()
jumps = Counter()
samples = {}
bestjump = 0
failure = None
ordered = sorted(tops, key=lambda w: (length[w], name(w)))
for idx, w in enumerate(ordered):
    I, deg, up, above = graph(w)
    L = length[w]
    tot['tops'] += 1
    tot['fixed maximal pairs'] += len(up)
    for x, neighbors in up.items():
        pos = [v for v in neighbors if deg[v] > L]
        masks = {jmask(v) for v in pos}
        paired = 1 in masks and 2 in masks
        assert (1 in masks) == (2 in masks)
        if paired:
            tot['pairs with positive c-only and d-only neighbors'] += 1
        if deg[x] != L:
            continue
        tot['zero-defect pairs'] += 1
        if x not in above:
            continue
        tot['zero at x, positive above'] += 1
        if any(m != 3 for m in masks):
            tot['of those, positive ineligible neighbor'] += 1
        if paired:
            tot['of those, paired single losses'] += 1
        good = [v for v in pos if jmask(v) == 3]
        z = next((v for v in pos if jmask(v) in (1,2)),
                 next((v for v in pos if jmask(v) != 3), above[x]))
        if not good:
            failure = w, x, z
            break
        j = min(length[v]-length[x] for v in good)
        jumps[j] += 1
        if paired:
            samples.setdefault('first paired-loss near miss', (w,x,z))
        if j > bestjump:
            bestjump = j
            samples['largest minimum eligible jump'] = w,x,z
    if failure:
        break
    if idx+1 == len(ordered) or length[ordered[idx+1]] != L:
        print('Finished length', L, 'cumulative counts', dict(tot),
              'shortest eligible positive jumps', sorted(jumps.items()), flush=True)

print('Processed', tot['tops'], 'of', len(tops), 'tops.')
if failure:
    print('COUNTEREXAMPLE')
    certificate(*failure)
else:
    print('NO COUNTEREXAMPLE IN BOUNDS.', dict(tot), 'jump histogram', sorted(jumps.items()))
    seen = set()
    for tag, sample in samples.items():
        if sample not in seen:
            print(tag)
            certificate(*sample)
            seen.add(sample)
```
