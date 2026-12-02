```python
from functools import lru_cache
from itertools import combinations

targets = ((25, 8), (29, 9))
w = 10

# The UNSAT results give alpha >= k. Find matching upper witnesses,
# including for period 7, where the best reported masks had alpha > k.
edges7 = list(combinations(range(7), 2))
bit = {e: 1 << j for j, e in enumerate(edges7)}
tri = [bit[a,b] | bit[a,c] | bit[b,c] for a,b,c in combinations(range(7), 3)]
ap = [bit[a,d] | bit[b,d] | bit[b,c] for a,b,c,d in combinations(range(7), 4)]
prefix = tri[0]
seed = None
score = None
count = prefix_count = 0
for m in range(1 << len(edges7)):
    if not all(m & t for t in tri) or any(m & t == t for t in ap):
        continue
    count += 1
    prefix_count += (m & prefix == prefix)
    key = (m & prefix != prefix, m.bit_count(), m)
    if score is None or key < score:
        score, seed = key, m
assert seed is not None
seed_edges = [e for e in edges7 if seed & bit[e]]
rows7 = tuple(sum(1 << (j-i-1) for a,j in seed_edges if a == i)
              for i in range(7))
print("7-vertex seeds with AP4=0 and alpha<=2:", count,
      "of which first 3 form a blue triangle:", prefix_count)
print("chosen seed, zero-based blue edges:", seed_edges, "rows:", rows7)

def adjacency(n, rows):
    adj = [0]*n
    for i in range(n):
        for j in range(i+1, min(i+w+1, n)):
            if rows[i % len(rows)] >> (j-i-1) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj

@lru_cache(None)
def alpha(n, rows):
    adj = adjacency(n, rows)
    @lru_cache(None)
    def f(V):
        if not V:
            return 0
        b = V & -V
        R = V ^ b
        return max(f(R), 1 + f(R & ~adj[b.bit_length()-1]))
    ans = f((1 << n)-1)
    f.cache_clear()
    return ans

# Look for a single period-8 mask attaining both target minima.
# All rotations are rotations of the row list, never of the finite order.
observed8 = [
    (14,25,68,9,4,5,10,1), (10,34,2,8,514,41,11,34),
    (15,48,5,2,540,1,1,1), (7,2,47,1,24,3,1,2),
    (7,24,3,9,1,1,3,35), (15,73,12,9,4,1,5,1)
]
pool = set()
for rows in observed8:
    for off in range(8):
        r = rows[off:] + rows[:off]
        hits = [(n,k) for n,k in targets if alpha(n,r) == k]
        if not hits:
            continue
        for s in reversed(range(w)):
            for i in range(8):
                if r[i] >> s & 1:
                    t = r[:i] + (r[i] ^ (1 << s),) + r[i+1:]
                    if all(alpha(n,t) == k for n,k in hits):
                        r = t
        pool.add(r)

def rank(r):
    return (-sum(alpha(n,r) == k for n,k in targets),
            max(x.bit_length() for x in r), sum(x.bit_count() for x in r), r)

def certify(n, k, rows):
    adj = adjacency(n, rows)
    ap4 = sum(bool(adj[a] & (1<<d) and adj[b] & (1<<d) and adj[b] & (1<<c))
              for a,b,c,d in combinations(range(n),4))
    # Coefficient t counts all red t-cliques, including the empty clique.
    @lru_cache(None)
    def poly(V):
        if not V:
            return (1,)
        b = V & -V
        R = V ^ b
        without = poly(R)
        with_b = (0,) + poly(R & ~adj[b.bit_length()-1])
        out = [0]*max(len(without),len(with_b))
        for i,x in enumerate(without): out[i] += x
        for i,x in enumerate(with_b): out[i] += x
        return tuple(out)
    coeff = poly((1<<n)-1)
    assert ap4 == 0 and len(coeff)-1 == alpha(n,rows) == k
    print(dict(n=n, k=k, p=len(rows), rows=rows, blue_AP4=ap4,
               alpha=len(coeff)-1, red_k_cliques=coeff[k],
               red_k_plus_one_cliques=0))

for n,k in targets:
    certify(n,k,rows7)
    certify(n,k,min((r for r in pool if alpha(n,r) == k), key=rank))
```
