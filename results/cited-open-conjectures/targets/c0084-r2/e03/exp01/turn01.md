```python
from collections import Counter

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))

def triangle_step(m, s):
    # Right multiplication: column j becomes column j - A[s,j] column s.
    return tuple(m[3*r+j] - A[s][j]*m[3*r+s]
                 for r in range(3) for j in range(3))

def affine_step(a, s):
    if s == 0:
        return (a[3]-4, a[1], a[2], a[0]+4)
    b = list(a)
    b[s-1], b[s] = b[s], b[s-1]
    return tuple(b)

def test(name, rank, identity, step, limit, J, expected):
    el, index = [identity], {identity: 0}
    word, length, support, parent, right = [()], [0], [0], [None], []
    for u, a in enumerate(el):
        row = []
        for s in range(rank):
            b = step(a, s)
            v = index.get(b, -1)
            if v < 0 and length[u] < limit:
                v = index[b] = len(el)
                el.append(b)
                word.append(word[u] + (s,))
                length.append(length[u] + 1)
                support.append(support[u] | (1 << s))
                parent.append((u, s))
            row.append(v)
        right.append(row)

    n = len(el)
    desc = [sum(1 << s for s, v in enumerate(row)
                if v >= 0 and length[v] < length[u])
            for u, row in enumerate(right)]
    maximal = [sum(1 << u for u in range(n) if desc[u] & K == K)
               for K in range(1 << rank)]

    ideal, down, up = [1], [()], [0]*n
    for y in range(1, n):
        p, s = parent[y]
        # All one-letter deletions of this reduced word, without requiring
        # the remaining word to be reduced. Strong exchange gives every
        # downward reflection endpoint, not just the lower covers.
        ds = (p,) + tuple(right[v][s] for v in down[p])
        assert len(set(ds)) == length[y]
        assert all(v >= 0 and length[v] < length[y] for v in ds)
        down.append(ds)
        for v in ds:
            up[v] |= 1 << y

        I = ideal[p]
        for v in bits(ideal[p]):
            u = right[v][s]
            assert u >= 0
            I |= 1 << u
        ideal.append(I)

    def label(u):
        digits = ''.join(map(str, word[u])) or 'e'
        return (digits, el[u]) if rank == 4 else digits

    tops = pairs = zeros = exceptional = failures = 0
    by_K, outcomes, examples = Counter(), Counter(), {}
    for w in bits(maximal[J]):
        if support[w] != (1 << rank) - 1:
            continue
        tops += 1
        I, L = ideal[w], length[w]
        deg = {u: length[u] + (I & up[u]).bit_count() for u in bits(I)}
        assert min(deg.values()) == L
        positive = sum(1 << u for u, d in deg.items() if d > L)
        below_positive = 0
        for z in bits(positive):
            below_positive |= ideal[z]

        bases = I & maximal[J]
        pairs += bases.bit_count()
        regular_bases = bases & ~positive
        zeros += regular_bases.bit_count()
        for x in bits(regular_bases & below_positive):
            exceptional += 1
            K = desc[x] & desc[w]
            key = tuple(bits(K))
            by_K[key] += 1
            if K == J:
                continue

            defective = up[x] & positive
            for s in range(rank):
                y = right[0][s]
                for i in word[x]:
                    y = right[y][i]
                    assert y >= 0
                if defective & (1 << y):
                    assert desc[y] & K == K
                    outcome = 'defective simple-left ascent'
                    break
            else:
                hits = defective & maximal[K]
                if hits:
                    y = next(bits(hits))
                    outcome = 'other defective eligible reflection'
                else:
                    outcome = 'FAIL'
                    failures += 1
                    z = next(z for z in bits(positive) if ideal[z] & (1 << x))
                    print('COUNTEREXAMPLE', name, 'K', key, 'L', L,
                          'x,d', (label(x), deg[x]), 'z,d', (label(z), deg[z]),
                          'w', label(w), 'all eligible upward endpoints and degrees',
                          [(label(v), deg[v]) for v in bits(up[x] & I & maximal[K])])
            outcomes[key, outcome] += 1
            if outcome != 'FAIL' and (key, outcome) not in examples:
                examples[key, outcome] = dict(w=label(w), L=L, x=label(x),
                                              dx=deg[x], y=label(y), dy=deg[y])

    print(name, 'ball/tops/pairs/zero/exceptional:', n, tops, pairs, zeros, exceptional)
    print('exceptional by K:', dict(sorted(by_K.items())))
    print('strict K outcomes:', dict(sorted(outcomes.items())), 'failures:', failures)
    for k, example in examples.items():
        print('surviving witness:', k, example)
    assert (tops, pairs, exceptional) == expected

test('hyperbolic (4,6,2)', 3, (1,0,0,0,1,0,0,0,1),
     triangle_step, 12, 1 << 1, (227, 11896, 24))
test('affine A3', 4, (1,2,3,4), affine_step, 14,
     (1 << 1) | (1 << 3), (402, 34049, 368))
```
