```python
from itertools import combinations, product

def search(p):
    pts = list(product(range(p), repeat=3))
    index = {x: i for i, x in enumerate(pts)}
    frame = [index[x] for x in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))]

    def normalize(v):
        inv = pow(next(a for a in v if a), -1, p)
        return tuple(a * inv % p for a in v)

    reps = {normalize(v) for v in pts[1:]}
    assert len(reps) == p*p + p + 1
    bits = {v: 1 << i for i, v in enumerate(sorted(reps))}

    # A single subtraction indexes the table of all signed coordinate differences.
    b = 2*p - 1
    key = [(x*b + y)*b + z for x, y, z in pts]
    offset = (p-1)*(b*b + b + 1)
    table = []
    for delta in product(range(1-p, p), repeat=3):
        v = tuple(a % p for a in delta)
        table.append(bits[normalize(v)] if any(v) else 0)

    def edge(i, j):
        return table[offset + key[j] - key[i]]

    def certify(chosen, mask):
        A = [pts[i] for i in chosen]
        assert len(set(A)) == len(A) == p
        dirs = set()
        for u, v in combinations(A, 2):
            d = tuple((y-x) % p for x, y in zip(u, v))
            lead = next(a for a in d if a)
            dirs.add(tuple((a * pow(lead, p-2, p)) % p for a in d))
        u, v, w = [tuple((a-b) % p for a, b in zip(q, A[0])) for q in A[1:4]]
        det = (u[0]*(v[1]*w[2]-v[2]*w[1]) -
               u[1]*(v[0]*w[2]-v[2]*w[0]) +
               u[2]*(v[0]*w[1]-v[1]*w[0])) % p
        assert det == 1 and len(dirs) <= p and sum(bits[d] for d in dirs) == mask
        return dict(p=p, points=A, directions=sorted(dirs), count=len(dirs), determinant=det)

    # Each candidate carries all directions of chosen + that candidate.
    def extend(chosen, candidates):
        need = p - len(chosen)
        for k in range(len(candidates) - need + 1):
            i, mi = candidates[k]
            if need == 1:
                return certify(chosen + [i], mi)
            children = []
            base = offset - key[i]
            for j, mj in candidates[k+1:]:
                m = mi | mj | table[base + key[j]]
                if m.bit_count() <= p:
                    children.append((j, m))
            if len(children) >= need - 1:
                found = extend(chosen + [i], children)
                if found is not None:
                    return found
        return None

    for y, start in ((0, 2), (1, 1)):
        for t in range(start, p):
            seed = frame + [index[t, y, 0]]
            mask = 0
            for i, j in combinations(seed, 2):
                mask |= edge(i, j)
            if mask.bit_count() > p:
                continue
            candidates = []
            for j in range(len(pts)):
                if j not in seed:
                    m = mask
                    for i in seed:
                        m |= edge(i, j)
                    if m.bit_count() <= p:
                        candidates.append((j, m))
            found = extend(seed, candidates)
            if found is not None:
                return found
    return None

for p in (7, 11, 13):
    witness = search(p)
    if witness is not None:
        print("COUNTEREXAMPLE:", witness, flush=True)
        break
    print("Exhausted without a counterexample:", p, flush=True)
```
