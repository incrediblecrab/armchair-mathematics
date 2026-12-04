```python
from collections import Counter
from itertools import product

V = range(81)
ALL = (1 << 81) - 1
bit = [1 << x for x in V]
vec = [tuple(x // 3**j % 3 for j in range(4)) for x in V]

def enc(coords):
    return sum((a % 3) * 3**j for j, a in enumerate(coords))

add = [[enc(a+b for a, b in zip(vec[x], vec[y])) for y in V] for x in V]
neg = [enc(-a for a in v) for v in vec]
reps = [x for x in range(1, 81) if x < neg[x]]
di = {x: i for i, r in enumerate(reps) for x in (r, neg[r])}
assert len(reps) == 40

def conjugate(v):
    a, b, c, d = v
    return enc((a+c, b+d-a-c, c, d-c))

def rotate(v):
    a, b, c, d = v
    return enc((-d, a-d, b-d, c-d))

def orbits(action):
    p = [di[action(vec[x])] for x in reps]
    assert sorted(p) == list(range(40))
    seen, out = set(), []
    for i in range(40):
        if i not in seen:
            o, j = [], i
            while j not in seen:
                seen.add(j)
                o.append(j)
                j = p[j]
            assert j == i
            out.append(o)
    return out

def unions(parts):
    out = [0]
    for part in parts:
        out += [s | part for s in out]
    return out

def families(k):
    O = orbits(conjugate if k == 6 else rotate)
    masks = [sum(1 << i for i in o) for o in O]
    first = sum(1 << o[0] for o in O)
    if k == 6:
        assert sorted(map(len, O)) == [1]*4 + [3]*12
        for s in unions(masks):
            yield s, first, 1
    else:
        assert list(map(len, O)) == [5]*8
        coord = {di[x] for x in (1, 3, 9, 27, enc((-1,)*4))}
        j = next(j for j, o in enumerate(O) if set(o) == coord)
        fixed = masks[j]
        others = [i for i in range(8) if i != j]
        for s in unions([masks[i] for i in others]):
            yield fixed | s, first, 1
        for h in others:
            bases = unions([masks[i] for i in others if i != h])
            for t in range(1, 31):
                rotations = {((t << i) | (t >> (5-i))) & 31 for i in range(5)}
                if t != min(rotations):
                    continue
                assert len(rotations) == 5
                part = sum(1 << p for i, p in enumerate(O[h]) if t >> i & 1)
                for s in bases:
                    yield fixed | part | s, (1 << 40)-1, 5

outside = [
    sum(1 << i for i, r in enumerate(reps)
        if sum(a*b for a, b in zip(vec[r], vec[n])) % 3)
    for n in reps
]

# Each byte table contributes eight pairs of opposite steps to all 81 rows.
rows = []
for j in range(5):
    block = [tuple(bit) if j == 0 else (0,)*81]
    for r in reps[8*j:8*j+8]:
        delta = [bit[add[x][r]] | bit[add[x][neg[r]]] for x in V]
        block += [tuple(a | b for a, b in zip(row, delta)) for row in block]
    rows.append(block)

def neighborhoods(s):
    blocks = [rows[j][(s >> (8*j)) & 255] for j in range(5)]
    return tuple(a|b|c|d|e for a,b,c,d,e in zip(*blocks))

def has_path(N, s, first, k):
    # 'available' excludes the closed neighborhoods of every earlier
    # path vertex except the current endpoint x.
    def extend(x, available, need):
        choices = N[x] & available
        if need == 1 or not choices:
            return bool(choices)
        after = available & ~N[x]
        if after.bit_count() < need-1:
            return False
        while choices:
            b = choices & -choices
            choices ^= b
            if extend(b.bit_length()-1, after, need-1):
                return True
        return False

    f = s & first
    while f:
        b = f & -f
        f ^= b
        if extend(reps[b.bit_length()-1], ALL ^ N[0], k-2):
            return True
    return False

def cover(N, target, centers, slots):
    if not target:
        return ()
    if slots == 0:
        return None
    if slots == 1:
        possible = centers
        while possible and target:
            b = target & -target
            target ^= b
            possible &= N[b.bit_length()-1]
        return ((possible & -possible).bit_length()-1,) if possible else None
    b = target & -target
    possible = centers & N[b.bit_length()-1]
    while possible:
        c = possible & -possible
        possible ^= c
        x = c.bit_length()-1
        ans = cover(N, target & ~N[x], centers & ~c, slots-1)
        if ans is not None:
            return (x,) + ans
    return None

def verify_cover(N, xs, target):
    covered = 0
    for x in xs:
        covered |= N[x]
    assert not (target & ~covered)

for k in (6, 7):
    total = connected = tested = 0
    free = []
    m = k-3
    for s, first, weight in families(k):
        total += weight
        if s.bit_count() <= 13 and not all(s & h for h in outside):
            continue
        connected += weight
        tested += 1
        N = neighborhoods(s)
        if not has_path(N, s, first, k):
            free.append((s, weight))
    assert total == {6: 65536, 7: 13568}[k]
    print("k, masks, connected, connected representatives tested, connected path-free:",
          k, total, connected, tested, sum(w for _, w in free), flush=True)

    local_fail, deeper = [], []
    gamma = Counter()
    degrees = Counter()
    for s, weight in free:
        N = neighborhoods(s)
        degrees[N[0].bit_count()-1] += weight
        local = cover(N, N[0], ALL ^ 1, m)
        if local is None:
            local_fail.append((s, weight))
        else:
            assert 0 not in local
            verify_cover(N, local, N[0])
        # Exact first capture layer of W_m on openings: by translation
        # put the first cop at zero and seek coverage of every opening.
        for g in range(1, m+1):
            rest = cover(N, ALL ^ N[0], ALL ^ 1, g-1)
            if rest is not None:
                verify_cover(N, (0,) + rest, ALL)
                assert local is not None
                gamma[g] += weight
                break
        else:
            if local is not None:
                deeper.append((s, weight))
    print("path-free degree histogram:", sorted(degrees.items()))
    print("local noncoverage:", sum(w for _, w in local_fail),
          "first masks:", [(hex(s), w) for s,w in local_fail[:20]])
    print("winning openings in first W layer, by minimum cops:", sorted(gamma.items()))
    print("local cover but need deeper W:", sum(w for _, w in deeper),
          "first masks:", [(hex(s), w) for s,w in deeper[:20]], flush=True)
```
