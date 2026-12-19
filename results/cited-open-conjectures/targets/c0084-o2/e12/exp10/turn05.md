```python
from collections import Counter
from itertools import product

# Independent replay: regular-weight orbit keys from integral Cartan matrices.
# Neither symbolic chunks nor the cap/run partition are used to form intervals.
def step(v, s, k):
    a, b, c = v
    if s == 0:
        return -a, b+a, c+2*a
    if s == 1:
        return a+b, -b, c+b
    return a+2*k*c, b+k*c, -c

rho = (1, 1, 1)

def walk(v, word, k):
    for s in word:
        v = step(v, s, k)
    return v

def replay(word, k, square_check=False):
    # k=1 gives (3,3,inf); k=3 gives (3,6,inf).
    v = walk(rho, word, k)
    peeling = []
    while v != rho:
        s = next(s for s in range(3) if v[s] < 0)
        peeling.append(s)
        v = step(v, s, k)
        assert len(peeling) <= len(word)
    word = peeling[::-1]
    N = len(word)

    # All reduced subwords of this one reduced top spelling, deduplicated
    # before the next letter. rho is strictly dominant, so its orbit is free.
    keys, ids = [rho], {rho: 0}
    parent, final, depth = [-1], [-1], [0]
    for s in word:
        for i in range(len(keys)):
            if keys[i][s] > 0:
                v = step(keys[i], s, k)
                if v not in ids:
                    ids[v] = len(keys)
                    keys.append(v)
                    parent.append(i)
                    final.append(s)
                    depth.append(depth[i]+1)
    size = len(keys)
    assert sum((-1)**d for d in depth) == (N == 0)
    right = [tuple(ids.get(step(v,s,k), -1) for s in range(3)) for v in keys]

    # D(p s) = {p} union {v s : v in D(p)} for the chosen reduced word.
    # This includes nonreduced deletion products.
    down, upcount = [()], [0]*size
    for i in range(1, size):
        p, s = parent[i], final[i]
        row = (p, *(right[v][s] for v in down[p]))
        assert len(row) == len(set(row)) == depth[i]
        assert all(v >= 0 and depth[v] < depth[i] for v in row)
        down.append(row)
        for v in row:
            upcount[v] += 1

    if square_check:
        words = [()]
        for i in range(1, size):
            words.append(words[parent[i]]+(final[i],))
        pairs = edges = 0
        for y in range(size):
            square_down = set()
            for x in range(size):
                delta = depth[y]-depth[x]
                if delta <= 0 or delta%2 == 0:
                    continue
                pairs += 1
                # (y x^{-1})^2=e iff y x^{-1} y=x.
                u = walk(keys[y], reversed(words[x]), k)
                if walk(u, words[y], k) == keys[x]:
                    square_down.add(x)
            assert square_down == set(down[y])
            edges += len(square_down)
        print("Independent involution check:", size, "vertices,", pairs,
              "opposite-parity pairs,", edges, "reflection edges", flush=True)

    defect = [depth[y]+upcount[y]-N for y in range(size)]
    assert min(defect) >= 0
    above, detectors = bytearray(size), [0]*size
    for y in sorted(range(size), key=depth.__getitem__, reverse=True):
        if defect[y] or above[y]:
            for x in down[y]:
                detectors[x] += defect[y] > 0
                if depth[y] == depth[x]+1:
                    above[x] = 1
    rows = [[0]*4 for _ in range(N+1)]
    for x, q in enumerate(defect):
        r = rows[N-depth[x]]
        r[0] += 1
        r[1] += q > 0
        r[2] += q == 0 and above[x]
        r[3] += q == 0 and above[x] and detectors[x] == 0
    return N, rows

a, b, c = (0,), (1,), (2,)
bulk = [(308,34), (384,42), (468,50), (560,58), (660,66)]
for i,j,k in [(1,2,1), (2,1,9), (8,8,7), (10,9,11)]:
    N, rows = replay((a+c)*i+b+(c+a)*j+b+(a+c)*k, 1)
    assert N == 2*(i+j+k)+2-2*(j==1)
    if i>=8 and j>=8 and k>=7:
        assert [(v,p) for v,p,_,_ in rows[8:13]] == bulk
    assert all(qual==bad==0 for _,_,qual,bad in rows[:13])
    print("Three-run replay", (i,j,k), "length", N, "full interval", sum(r[0] for r in rows),
          "rows 8–12 (vertices,positive,qualifying,bad)", rows[8:13], flush=True)

def caps(s, t, m):
    return [()] + [tuple((s,t)[(i+j)%2] for i in range(d))
                   for d in range(1,m+1) for j in range(1 if d==m else 2)]

counts = {}
for n in range(1,8):
    total = [0]*4
    for L,R in product(caps(0,1,3), caps(1,2,6)):
        N, rows = replay(L+(c+a)*n+R, 3,
                         square_check=(n==4 and len(L)==3 and len(R)==6))
        assert N == len(L)+2*n+len(R)
        for r in rows:
            for d in range(4):
                total[d] += r[d]
    counts[n] = tuple(total)
    print("Single-middle replay n =", n, "(vertices,positive,qualifying,bad)", total, flush=True)
assert tuple(map(sum,zip(*(counts[n] for n in range(1,5))))) == (23442,5996,0,0)
assert all(row[2:] == (0,0) for row in counts.values())
print("Tail increments across all 72 caps:",
      [tuple(x-y for x,y in zip(counts[n],counts[n-1])) for n in (5,6,7)])
```
