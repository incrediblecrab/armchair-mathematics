```python
from itertools import combinations
from collections import Counter

masks = (1416,2060,35,579,1346,148,2200,608,1556,2180,2337,546)
V = range(12)
adj = [[v for v in V if masks[u] >> v & 1] for u in V]
arcs = [(u,v) for u in V for v in adj[u]]
indeg = [sum(v in row for row in adj) for v in V]
heavy = [(u,v) for u,v in arcs if len(adj[u]) > 3 and indeg[v] > 3]
tree = set(heavy) | {(0,3)}
free = [e for e in arcs if e not in tree]
assert all(u not in adj[u] and sorted((len(adj[u]),indeg[u])) == [3,4] for u in V)
assert len(tree) == 11 and len(heavy) == 10 and len(free) == 31
component = {0}
for _ in V:
    for u,v in tree:
        if u in component or v in component:
            component.update((u,v))
assert len(component) == 12

signings = list(combinations(range(31),4))
n = len(signings)
assert n == 31465
domain = (1 << n) - 1
nb = (n+7)//8
columns = [bytearray(nb) for _ in free]
for j, signing in enumerate(signings):
    for a in signing:
        columns[a][j//8] |= 1 << (j%8)
negative = dict.fromkeys(tree,0)
negative.update((e,int.from_bytes(col,"little")) for e,col in zip(free,columns))

# Bit j of good[M] means that signing j gives an even bypass with
# interior exactly M. All heavy arcs have even (zero) sign.
survivors = domain
blocked_columns = []
for s,t in heavy:
    index = {v:1<<i for i,v in enumerate(v for v in V if v not in (s,t))}
    good = [0]*1024
    def visit(u, interior, odd):
        for v in adj[u]:
            if v == s:
                continue
            parity = odd ^ negative[u,v]
            if v == t:
                if interior:
                    good[interior] |= domain ^ parity
            elif not interior & index[v]:
                visit(v, interior | index[v], parity)
    visit(s,0,0)
    subset = good.copy()
    for b in index.values():
        for m in range(1024):
            if m & b:
                subset[m] |= subset[m^b]
    possible = [m for m,x in enumerate(good) if x]
    blocked = 0
    for i,a in enumerate(possible):
        for b in possible[:i]:
            if not a & b:
                blocked |= good[a] & good[b] & subset[1023 ^ (a|b)]
    survivors &= ~blocked
    blocked_columns.append(blocked.to_bytes(nb,"little"))
    print("heavy", (s,t), "blocked individually", blocked.bit_count(),
          "cumulative survivors", survivors.bit_count())
print("histogram: number of base heavy arcs with a bypass triple -> signings",
      sorted(Counter(sum((col[j//8] >> (j%8)) & 1 for col in blocked_columns)
                     for j in range(n)).items()))
print("common bypass-filter survivors:", survivors.bit_count(), flush=True)

W = range(24)
deletions = [sum(1<<v for v in S) for r in range(3) for S in combinations(W,r)]
assert len(deletions) == 301
allowed = [sum(1<<j for j,S in enumerate(deletions) if not S>>v & 1) for v in W]
roots = [0]*24
for j,S in enumerate(deletions):
    roots[next(v for v in W if not S>>v & 1)] |= 1<<j

# Run reachability for all 301 deletion sets in parallel, one bit per set.
def closure(pred, seeds):
    reach = seeds.copy()
    while True:
        changed = False
        for v,us in enumerate(pred):
            bits = reach[v]
            for u in us:
                bits |= reach[u]
            bits &= allowed[v]
            if bits != reach[v]:
                reach[v] = bits
                changed = True
        if not changed:
            return reach

hist = Counter()
per_arc = Counter()
candidate_count = 0
while survivors:
    bit = survivors & -survivors
    survivors ^= bit
    neg = {free[a] for a in signings[bit.bit_length()-1]}
    out = [[] for _ in W]
    pred = [[] for _ in W]
    for u,v in arcs:
        for i in (0,1):
            x,y = 2*u+i, 2*v+(i ^ int((u,v) in neg))
            out[x].append(y)
            pred[y].append(x)
    fwd,rev = closure(pred,roots),closure(out,roots)
    strong = fwd == allowed and rev == allowed
    witnesses = {}
    for u,v in heavy:
        for i in (0,1):
            x,y = 2*u+i,2*v+i
            seed = [0]*24
            seed[x] = allowed[x]
            pred[y].remove(x)
            reach = closure(pred,seed)
            pred[y].append(x)
            cuts = allowed[x] & allowed[y] & ~reach[y]
            if cuts:
                j = (cuts & -cuts).bit_length()-1
                witnesses[x,y] = deletions[j]
                if strong:
                    per_arc[x,y] += 1
        assert ((2*u,2*v) in witnesses) == ((2*u+1,2*v+1) in witnesses)
    hist[strong,len(witnesses)] += 1
    if strong and len(witnesses) == 20:
        candidate_count += 1
        if candidate_count == 1:
            cert = []
            for x in W:
                for y in out[x]:
                    if (x,y) in witnesses:
                        S = witnesses[x,y]
                    elif len(out[x]) == 3:
                        S = sum(1<<v for v in out[x] if v != y)
                    else:
                        assert len(pred[y]) == 3
                        S = sum(1<<u for u in pred[y] if u != x)
                    X = {x}
                    todo = [x]
                    while todo:
                        u = todo.pop()
                        for v in out[u]:
                            if (u,v) != (x,y) and not S>>v & 1 and v not in X:
                                X.add(v)
                                todo.append(v)
                    assert S.bit_count() <= 2 and y not in X and not S>>y & 1
                    assert [(u,v) for u in X for v in out[u]
                            if v not in X and not S>>v & 1] == [(x,y)]
                    cert.append((x,y,S,sum(1<<v for v in X)))
            print("COUNTEREXAMPLE negative base arcs:", sorted(neg))
            print("vertex label 2*u+i; outgoing masks:", [sum(1<<v for v in row) for row in out])
            print("all 301 deletions strong; certificates (tail,head,S_mask,X_mask):", cert)
print("survivor histogram (strongly 3-connected, heavy copies with cuts) -> signings:",
      sorted(hist.items()))
print("strong survivors:", sum(c for (strong,h),c in hist.items() if strong))
print("survivors with all 20 cuts:", sum(c for (strong,h),c in hist.items() if h == 20))
print("certified counterexamples:", candidate_count)
```
