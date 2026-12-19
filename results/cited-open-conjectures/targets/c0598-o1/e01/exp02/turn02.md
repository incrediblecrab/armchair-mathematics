```python
from itertools import combinations, permutations, product
from string import ascii_lowercase

roles = [(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)]
def bit(i, j):
    return 1 << roles.index(tuple(sorted((i, j))))
pairs = list(combinations(range(6), 2))
need = sum(1 << t for t, (u, v) in enumerate(pairs) if v > u+1)

# Find a path valid throughout the mask interval lo <= F <= hi
# (in the subset order), regardless of all multiple-equality bits.
def witness(lo, hi):
    rows = []
    for a in product(range(-1, 3), repeat=6):
        s = 0
        for t, (u, v) in enumerate(pairs):
            if a[u] < 0 or a[v] < 0:
                continue
            b = bit(a[u], a[v])
            if (v == u+1 and hi & b) or (v > u+1 and not lo & b):
                break
            s |= 1 << t
        else:
            if s & need:
                s |= sum(1 << (15+3*u+i) for u, i in enumerate(a) if i >= 0)
                rows.append((s, a))
    rows.sort(key=lambda r: -(r[0] & need).bit_count())
    by = [sum(1 << h for h,(s,a) in enumerate(rows) if s >> c & 1)
          for c in range(33)]
    conflicts = []
    for s, a in rows:
        mask = 0
        for c in range(33):
            if s >> c & 1:
                mask |= by[c]
        conflicts.append(mask)
    def dfs(left, avail):
        if not left:
            return ()
        opts = min((by[t] & avail for t in range(15) if left >> t & 1),
                   key=int.bit_count)
        while opts:
            b = opts & -opts
            opts ^= b
            h = b.bit_length()-1
            rest = dfs(left & ~rows[h][0], avail & ~conflicts[h])
            if rest is not None:
                return (h,) + rest
        return None
    sol = dfs(need, (1 << len(rows))-1)
    if sol is None:
        return None
    A = [[None]*3 for _ in range(6)]
    for h, s in enumerate(sol):
        for u, i in enumerate(rows[s][1]):
            if i >= 0:
                A[u][i] = ascii_lowercase[h]
    fresh = iter(ascii_lowercase[len(sol):])
    return [''.join(next(fresh) if x is None else x for x in v) for v in A]

def requirements(A):
    assert len(set(A)) == 6 and all(len(set(a)) == 3 for a in A)
    reject = accept = 0
    for u,v in pairs:
        eq = [bit(i,j) for i in range(3) for j in range(3) if A[u][i] == A[v][j]]
        assert len(eq) <= 1
        if v == u+1:
            accept |= sum(eq)
        else:
            assert len(eq) == 1
            reject |= eq[0]
    assert not reject & accept
    return reject,accept

positive = {m for m in range(64) if all(any(m & bit(i,j) for j in range(3))
                                          for i in range(3))}
covered = set()
for lo, hi in [(41,63), (12,63), (6,23), (22,63), (6,7)]:
    if lo in covered and hi in covered and positive <= covered:
        break
    A = witness(lo,hi)
    if A is None:
        print("No linear template for interval",lo,hi)
        continue
    r,a = requirements(A)
    assert r & lo == r and a & hi == 0
    hits = set()
    for p in permutations(range(3)):
        R,B = requirements([''.join(v[i] for i in p) for v in A])
        hits |= {m for m in positive if m & R == R and m & B == 0}
    print('template', ' '.join(A), 'must reject', r, 'must accept', a,
          'covers',len(hits),'new',len(hits-covered))
    covered |= hits
print("Positive masks",len(positive),"without a certificate",sorted(positive-covered))

# Count inverse-orbits of the remaining equality patterns for distinct triples.
for k in (2,3):
    patterns = {tuple(zip(d,im)) for d in combinations(range(3),k)
                for im in permutations(range(3),k)}
    patterns.discard(((0,0),(1,1),(2,2)))
    orbits = {min(p,tuple(sorted((j,i) for i,j in p))) for p in patterns}
    print('rank',k,'free inverse-orbits',len(orbits))
```
