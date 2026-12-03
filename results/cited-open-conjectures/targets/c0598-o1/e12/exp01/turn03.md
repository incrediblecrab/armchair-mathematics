```python
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Solver

# A square-biclique branch with a triangle on one of its edges.
# Labels 0..15 are represented by 8*i in the benchmark. The two
# further vertices are represented by 3 (opposite 0) and 1.
labels = [8*i for i in range(16)] + [3, 1]
B = (0, 1, 3, 2)
S = {1, 2} | {8*d+j for d in (1, 2, 4, 8, 15) for j in range(8)}
G = tuple(sum(1 << j for j,y in enumerate(labels) if (x ^ y) in S)
          for x in labels)
n = len(G)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def p6(G):
    def dfs(x, allowed, path):
        if len(path) == 6:
            return path
        for y in bits(allowed & G[x]):
            r = dfs(y, allowed & ~G[x], path+(y,))
            if r:
                return r
    for i in range(len(G)):
        r = dfs(i, ((1 << len(G))-1) ^ (1 << i), (i,))
        if r:
            return r
assert not p6(G)
print('marked square, triangle, seed order:', B, (0,17,1), n, flush=True)

def patterns(k):
    out = {}
    for p in permutations(range(6)):
        A = [0]*6
        for i,j in zip(p,p[1:]):
            A[i] |= 1 << j
            A[j] |= 1 << i
        if k == 4 and not A[4] & (1 << 5):
            continue
        key = sum(((A[i] >> j) & 1) << h for h,(i,j) in
                  enumerate(combinations(range(k),2)))
        ms = tuple(A[i] & ((1 << k)-1) for i in range(k,6))
        out.setdefault(key,set()).add(ms)
    return out

one,two = patterns(5),patterns(4)
def key(sub):
    return sum(((G[i] >> j) & 1) << h for h,(i,j) in
               enumerate(combinations(sub,2)))

clauses = []
for sub in combinations(range(n),5):
    for (m,) in one.get(key(sub),()):
        clauses.append([-(j+1) if m >> i & 1 else j+1
                        for i,j in enumerate(sub)])
types = []
with Solver(name='g3', bootstrap_with=clauses) as so:
    so.add_clause([n, -n])
    while so.solve():
        model = so.get_model()[:n]
        types.append(sum(1 << (abs(j)-1) for j in model if j>0))
        so.add_clause([-j for j in model])
types.sort()
D = len(types)
print('all P6-free one-vertex types:', D, flush=True)
ALL = (1 << D)-1
on = [sum(1 << i for i,t in enumerate(types) if t >> j & 1)
      for j in range(n)]
edges = [ALL]*D
for sub in combinations(range(n),4):
    forbidden = two.get(key(sub))
    if not forbidden:
        continue
    groups = [ALL]
    for j in sub:
        groups = [m & ~on[j] for m in groups] + [m & on[j] for m in groups]
    for h,w in forbidden:
        if groups[w]:
            for i in bits(groups[h]):
                edges[i] &= ~groups[w]
print('ordered adjacent two-fresh types (repeated types allowed):',
      sum(m.bit_count() for m in edges), flush=True)

# When testing one obligation, path vertices other than x may all be
# made fresh: clone any reused seed vertex as a false twin. False-twin
# duplication preserves P6-freeness (P6 has no nontrivial modules).
# A shortest connector path in a P6-free component has at most 4 edges.
# This type walk is an overapproximation for length >=3, exact at 1,2.
for dom in (False, True):
    space = ALL if not dom else on[B[0]]|on[B[1]]|on[B[2]]|on[B[3]]
    hist = Counter()
    failures = []
    trace = None
    for v in range(n):
        safe = space & ~on[v]
        for x in range(n):
            if v==x or G[v] >> x & 1:
                continue
            front = safe & on[x]
            seen = front
            layers = [front]
            for d in range(2,5):
                nxt = 0
                for i in bits(front):
                    nxt |= edges[i]
                front = nxt & safe & ~seen
                seen |= front
                layers.append(front)
            for a in range(n):
                if a != x and not G[a] >> x & 1:
                    d = 0
                else:
                    d = next((i for i,f in enumerate(layers,1) if f & ~on[a]),-1)
                hist[d] += 1
                if d == -1:
                    failures.append((v,x,a))
                if (v,x,a)==(0,16,1):
                    trace = (d, [f.bit_count() for f in layers],
                             [(f & ~on[a]).bit_count() for f in layers],
                             [types[i] for i in bits(layers[0])][:30])
    print('square domination required?',dom,'types',space.bit_count(),
          'distance histogram (-1 = impossible)',sorted(hist.items()))
    print('first blocked triples',failures[:20],
          'focus (v,x,a)=(0,16,1):',trace,flush=True)
```
