```python
from itertools import combinations_with_replacement, product
from collections import Counter

# Normalize by m=n-s. Remove complement-isolated cells: they contribute
# neither missing edges nor weight to a minimum exclusion set for a repair.
edges0 = [(u,v) for i in range(4) for u,v in
          ((0,2+2*i),(2+2*i,3+2*i),(1,3+2*i))]
def prepare(S):
    V = sorted(S)
    edges = [(V.index(u), V.index(v)) for u,v in edges0 if u in S and v in S]
    d = len(V)
    adj = [set() for _ in V]
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    if not edges or not all(adj):
        return None
    opts = []
    for u,v in edges:
        free = sorted(set(range(d)) - adj[u] - adj[v])
        independent = [set()]
        for t in free:
            independent += [I | {t} for I in independent if not (I & adj[t])]
        opts.append([tuple(sorted(set(range(d))-I)) for I in independent
                     if all(t in I or adj[t] & I for t in free)])
    left = [j for j,t in enumerate(V) if t == 0 or t in (3,5,7,9)]
    right = sorted(set(range(d))-set(left))
    return edges, adj, opts, left, right

models = []
for x,y in product(range(2),repeat=2):
    for pairs in combinations_with_replacement(range(4),4):
        S = ({0} if x else set()) | ({1} if y else set())
        for i,p in enumerate(pairs):
            if p&1: S.add(2+2*i)
            if p&2: S.add(3+2*i)
        model = prepare(S)
        if model:
            models.append(((x,y,pairs),model))

def check(model, Q, target, discrete, limit):
    edges, adj, opts, left, right = model
    d = len(adj)
    stack = [([int(discrete)]*d,[Q]*d)]
    nodes = 0
    while stack:
        lo,hi = stack.pop()
        nodes += 1
        if nodes > limit:
            return nodes, "node limit"
        degcap = [sum(hi[j] for j in ns) for ns in adj]
        for (u,v), options in zip(edges,opts):
            live = []
            for O in options:
                slack = Q-sum(lo[j] for j in O)
                if slack >= 0:
                    live.append((O,slack))
            if not live:
                break
            for j in live[0][0]:
                if all(j in O for O,_ in live):
                    hi[j] = min(hi[j], lo[j]+max(r for _,r in live))
            r = max(r for _,r in live)
            for j in (u,v):
                degcap[j] = min(degcap[j],sum(lo[t] for t in adj[j])+r)
        else:
            for j in range(d):
                degcap[j] = min(degcap[j],sum(hi[t] for t in adj[j]))
            if min(sum(hi[j]*degcap[j] for j in side)
                   for side in (left,right)) <= target:
                continue
            j = max(range(d),key=lambda j:(hi[j]-lo[j])*degcap[j])
            if hi[j]-lo[j] < (1 if discrete else 2):
                return nodes, ("unresolved box",lo,hi)
            mid = (hi[j]+lo[j])//2
            a,b = hi.copy(),lo.copy()
            a[j],b[j] = mid,mid+int(discrete)
            stack.extend(((lo,a),(b,hi)))
    return nodes,None

# The all-real check uses overlapping closed boxes. Every active cell
# weighs <= m, since it is in every exclusion set for an incident edge.
# D <= (2/5)m^2 suffices for every integer m >= 15.
stats = Counter()
failed = []
for key,model in models:
    for m in [*range(3,15),0]:
        Q = m or 320
        target = (2 if m==3 else 4 if m==4 else (m-1)*(m-2)//2) if m else 2*Q*Q//5
        nodes,err = check(model,Q,target,bool(m),100000)
        label = "finite" if m else "homogeneous"
        stats[label,"nodes"] += nodes
        stats[label,"closed" if err is None else "unresolved"] += 1
        if err:
            failed.append((key,m,err))
print("nonisolated support patterns:",len(models))
print("search totals:",dict(stats))
print("unresolved:",len(failed),failed[:6])
```
