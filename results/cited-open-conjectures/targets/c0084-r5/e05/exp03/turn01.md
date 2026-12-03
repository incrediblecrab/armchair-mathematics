```python
from collections import Counter
from functools import lru_cache

# State of w: the four simple-coroot pairings of w^{-1} rho.
# rho has all pairings 1 and trivial stabilizer. step(v,i) appends i on the right.
E = (1, 1, 1, 1)
def step(v, i):
    a, b, c, d = v
    if i == 0: return (-a, b+a, c, d)
    if i == 1: return (a+b, -b, c+b, d)
    if i == 2: return (a, b+3*c, -c, d+c)
    return (a, b, c+d, -d)

def apply(v, word):
    for i in word:
        v = step(v, i)
    return v

def fmt(word):
    return ''.join('abcd'[i] for i in word) or 'e'

def eligible(v):
    return v[0] < 0 and v[3] < 0

def retained(v):
    return ('a' if v[0] < 0 else '') + ('d' if v[3] < 0 else '') or '-'

V, words, idx = [E], [()], {E: 0}
for u, v in enumerate(V):
    if len(words[u]) == 14:
        continue
    for i in range(4):
        if v[i] > 0:
            z = step(v, i)
            if z not in idx:
                idx[z] = len(V)
                V.append(z)
                words.append(words[u] + (i,))
L = list(map(len, words))
R = [tuple(idx.get(step(v, i), -1) for i in range(4)) for v in V]

@lru_cache(None)
def length(v):
    if v in idx:
        return L[idx[v]]
    i = next(i for i in range(4) if v[i] < 0)
    return 1 + length(step(v, i))

# Strong exchange: all single-letter deletions, even nonreduced products.
down = [()] * len(V)
up = [[] for _ in V]
for u in range(1, len(V)):
    i = words[u][-1]
    p = R[u][i]
    ds = (p,) + tuple(R[z][i] for z in down[p])
    assert len(set(ds)) == L[u] and all(0 <= z < u for z in ds)
    down[u] = ds
    for z in ds:
        up[z].append(u)

tops = [u for u,v in enumerate(V) if eligible(v)]
above = [0] * len(V)
for j,w in enumerate(tops):
    above[w] = 1 << j
for u in reversed(range(len(V))):
    for z in down[u]:
        if L[z]+1 == L[u]:
            above[z] |= above[u]

def topbits(v):
    return above[idx[v]] if v in idx else 0

@lru_cache(None)
def degree(j, u):
    bit = 1 << j
    return L[u] + sum(bool(above[z] & bit) for z in up[u])

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

P = [()]
for n in range(1, 7):
    for s in ((1, 2) if n < 6 else (1,)):
        P.append(tuple(s if i%2 == 0 else 3-s for i in range(n)))
groups = {}
for g in words:
    if len(g) > 3:
        break
    H = frozenset(apply(E, g+p+g[::-1]) for p in P)
    assert len(H) == 12
    groups.setdefault(H, g)

print('ball, J-maximal tops, distinct conjugates:', len(V), len(tops), len(groups), flush=True)
cosets = Counter()
templates, realized, base_templates, base_hits = Counter(), Counter(), Counter(), Counter()
zero_hits, eligible_positive = Counter(), Counter()
best, examples = {}, {}
distinct_both, distinct_zero, counterexamples = set(), set(), set()

for H,g in groups.items():
    for m in words:
        if len(m) > 5:
            break
        C = [apply(h,m) for h in H]
        ls = {v:length(v) for v in C}
        if min(ls.values()) != len(m):
            continue
        assert sum(n == len(m) for n in ls.values()) == 1
        cosets[fmt(g)] += 1
        # The dihedral coset graph is K_{6,6}, bipartitioned by ambient
        # length parity. Intrinsic rank is the number of downward edges.
        ranks = [[] for _ in range(7)]
        for v,n in ls.items():
            r = sum(t < n and (n-t)%2 == 1 for t in ls.values())
            ranks[r].append(v)
        assert list(map(len,ranks)) == [1,2,2,2,2,2,1]
        for k in range(2, 6):
            templates[k] += 1
            v1,v2 = ranks[k]
            B = topbits(v1) & topbits(v2)
            for v in ranks[k+1]:
                B &= ~topbits(v)
            realized[k] += B.bit_count()
            exits = ranks[k-1]
            bad = sum(not eligible(v) for v in exits)
            for x in ranks[k-2]:
                if not eligible(x):
                    continue
                base_templates[k,bad] += 1
                base_hits[k,bad] += B.bit_count()
                if not B:
                    continue
                u = idx[x]
                ys = tuple(sorted(idx[v] for v in exits))
                for j in bits(B):
                    bit = 1 << j
                    w = tops[j]
                    assert above[u] & bit and all(y in up[u] and above[y] & bit for y in ys)
                    q = degree(j,u) - L[w]
                    assert q >= 0
                    if bad == 2:
                        distinct_both.add((j,u))
                    if q == 0:
                        zero_hits[k,bad] += 1
                        assert all(degree(j,y) > L[w] for y in ys)
                    kind = (bad, q == 0)
                    key = (q, L[w], words[w], words[u], g, m, k)
                    if kind not in best or key < best[kind]:
                        best[kind] = key
                        examples[kind] = (j,u,g,m,k,ys)
                    if bad == 2 and q == 0:
                        distinct_zero.add((j,u))
                        npos = sum(1 for y in up[u] if above[y] & bit
                                   and eligible(V[y]) and degree(j,y) > L[w])
                        eligible_positive[npos] += 1
                        if npos == 0:
                            counterexamples.add((j,u))
                            examples['counterexample'] = (j,u,g,m,k,ys)

print('coset minima by shortest conjugator:', sorted(cosets.items()))
print('k : coset templates, realized (coset,top) incidences, then triples indexed by 0/1/2 rejected exits')
for k in range(2,6):
    print(k, templates[k], realized[k],
          'J-base templates', [base_templates[k,b] for b in range(3)],
          'with top', [base_hits[k,b] for b in range(3)],
          'with top and zero defect', [zero_hits[k,b] for b in range(3)])
print('both exits rejected: distinct (x,w), distinct zero (x,w), counterexamples:',
      len(distinct_both), len(distinct_zero), len(counterexamples))
print('zero-base both-rejected incidences by number of positive eligible neighbors:',
      sorted(eligible_positive.items()))

def show(label, rec):
    j,u,g,m,k,ys = rec
    w = tops[j]
    bit = 1 << j
    print(label, 'g, minimum, k, x, w:', fmt(g), fmt(m), k, fmt(words[u]), fmt(words[w]))
    print('length(w), degree(x):', L[w], degree(j,u))
    print('forced exits (word, retained J, degree):',
          [(fmt(words[y]), retained(V[y]), degree(j,y)) for y in ys])
    print('ALL upward products (word, retained J, degree):',
          [(fmt(words[y]), retained(V[y]), degree(j,y)) for y in up[u] if above[y] & bit])

if 'counterexample' in examples:
    show('COUNTEREXAMPLE', examples['counterexample'])
else:
    for b in (2,1,0):
        available = [key for key in ((b,True),(b,False)) if key in examples]
        if available:
            show('Closest realized case', examples[available[0]])
            break
```
