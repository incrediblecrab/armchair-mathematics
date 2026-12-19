```python
from itertools import product
from collections import Counter, deque

# Independent positive-certificate check: keep only three rim patterns and
# require every vertex, including every current rim vertex, to be satisfied
# after every move. A surviving path is therefore an actual coloring.
C = range(4)
patterns = {"R": (0,1,2,3), "P": (0,1,0,2), "Q": (0,1,2,1)}
def canon(c):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in c)
name = {c: t for t, c in patterns.items()}

seed_edges = [(0,1),(1,2),(2,3),(3,0),(1,3),
              (4,0),(4,1),(4,3),(5,2),(5,1),(5,3)]
def neighborhoods(n, edges):
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj

def good(c, adj, vertices):
    return all(len({c[u] for u in adj[v]}) >= min(3,len(adj[v]))
               for v in vertices)

adj = neighborhoods(6, seed_edges)
seed = [Counter(), Counter()]  # initial poles distinct, equal
for c in product(C, repeat=6):
    t = name.get(canon(c[:4]))
    if t and good(c, adj, range(6)):
        seed[c[0] == c[2]][t] += 1
print("fully satisfied labeled seed colorings in retained types:", seed)

def local(t, i, guarded):
    l, r = (i-1)%4, (i+1)%4
    edges = [(4,l),(4,i),(4,r)]
    if guarded:
        edges += [(5,l),(5,i),(5,4),(6,r),(6,i),(6,4)]
    n = 7 if guarded else 5
    adj = neighborhoods(n, edges)
    out = set()
    for fresh in product(C, repeat=n-4):
        c = patterns[t] + fresh
        # The four old vertices were already satisfied and lose no edges.
        if good(c, adj, range(4,n)):
            rim = list(c[:4])
            rim[i] = c[4]
            dest = name.get(canon(rim))
            if dest:
                out.add(dest)
    return frozenset(out)

letters = list(product(C,(0,1)))
M = {(i,g,t): local(t,i,g) for i,g in letters for t in patterns}
def show(S):
    return ''.join(t for t in patterns if t in S) or '-'
for i,g in letters:
    print("letter", (i,g), "images of R,P,Q:", *(show(M[i,g,t]) for t in patterns))

def step(S, i, g):
    return frozenset().union(*(M[i,g,t] for t in S))
def go(pair, letter):
    return tuple(step(S, *letter) for S in pair)

p = tuple(frozenset(s) for s in seed)
prefix = []
while p not in prefix:
    prefix.append(p)
    p = go(p, (3,1))
print("prefix phases (distinct,equal):", [tuple(map(show,x)) for x in prefix],
      "then returns to phase", 1+prefix.index(p))

for m, initial in enumerate(prefix,1):
    seen, queue, transitions = {initial}, deque([initial]), 0
    while queue:
        p = queue.popleft()
        for letter in letters:
            q = go(p, letter)
            transitions += 1
            if q not in seen:
                seen.add(q)
                queue.append(q)
    print("m =", m, "reachable ordered pairs =", len(seen),
          "transitions =", transitions,
          "minimum surviving union size =", min(len(d|e) for d,e in seen),
          "reachable unions =", sorted({show(d|e) for d,e in seen}),
          "distinct/equal/both branches dead =",
          (sum(not d for d,e in seen), sum(not e for d,e in seen),
           sum(not (d|e) for d,e in seen)))
```
