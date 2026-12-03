```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

# Finite envelope for the same four-exception search, including unbounded s
# and unbounded numbers of petals. These are necessary tests, not saturation.
pairs = list(combinations(range(4), 2))
def image(f, p):
    return sum(((f >> pairs.index(tuple(sorted((p[i],p[j]))))) & 1) << k
               for k,(i,j) in enumerate(pairs))
perms = list(permutations(range(4)))
Flist = [f for f in range(64) if all(image(f,p) >= f for p in perms)]
P = [t for a in range(1,5) for t in combinations_with_replacement(range(16),a)]
a = np.array([len(t) for t in P], dtype=np.int16)
# V[S] marks the vertices within each petal complete to the exceptions S.
V = np.array([[sum(1<<j for j,b in enumerate(t) if b&S == S)
               for t in P] for S in range(16)],dtype=np.uint8)
pc = np.array([u.bit_count() for u in range(16)],dtype=np.int16)
Z = pc[V]
excess = 6*(a*(a-1)//2 + sum(Z[1<<i] for i in range(4))) - 5*a
layouts = [t for r in range(1,9) for t in combinations_with_replacement(range(1,5),r)]
counts = np.array([[t.count(j) for j in range(1,5)] for t in layouts],dtype=np.int32)
orders = np.arange(1,5)
survive = np.zeros((29,len(layouts)),bool)
ub = Counter()
best_r = (-1,None)
best_s = (-1,None)
hist = Counter()
inf = 10000
for f in Flist:
    adj = [0]*4
    for j,(u,v) in enumerate(pairs):
        if f>>j&1:
            adj[u] |= 1<<v
            adj[v] |= 1<<u
    autos = [p for p in perms if image(f,p)==f]
    Ts = {}
    for U in range(1,16):
        Ts[U] = [t for t in range(16) if not t&U and all(
            (U|t) & ~(adj[i]|1<<i) == 0 for i in range(4) if t>>i&1)]
    # For c not adjacent to x, their common s-clique has at most
    # s-d_x core vertices, four petal vertices, and deg_F(x) exceptions.
    from itertools import product
    for d in product(*(range(5+b.bit_count()) for b in adj)):
        L = sum(d)
        if L<4 or any(tuple(d[i] for i in p)<d for p in autos):
            continue
        hist['core profiles'] += 1
        loss = [max((d[i] for i in range(4) if S>>i&1),default=0)
                for S in range(16)]
        ok = np.ones(len(P),bool)
        req = []
        for i in range(4):
            U = 1<<i
            if not d[i]:
                continue
            cover = V[U].copy()
            possible = np.zeros(len(P),bool)
            for t in Ts[U]:
                good = Z[U|t] + t.bit_count() >= loss[U|t]
                possible |= good
                cover |= V[t] * good
            # Every x--p nonedge needs a common s-clique; the clique can
            # only use core vertices, vertices of p's petal and exceptions.
            ok &= (cover == V[0])
            req.append(possible)
        if not ok.any():
            continue
        for j,(u,v) in enumerate(pairs):
            if f>>j&1:
                continue
            U = (1<<u)|(1<<v)
            possible = np.zeros(len(P),bool)
            for t in Ts[U]:
                possible |= Z[U|t] + t.bit_count() >= loss[U|t]
            req.append(possible)
        def costs(mask):
            return np.array([excess[mask&(a==j)].min(initial=inf)
                             for j in orders],dtype=np.int32)
        c = costs(ok)
        assert min(c)>0
        # The strict counterexample cutoff, multiplied by six.
        budget = 15 + 6*(L-f.bit_count())
        witnesses = [costs(ok & cond) for cond in req]
        peak = max([min(c)]+[min(w) for w in witnesses])
        if peak>budget:
            continue
        R = 1 + (budget-peak)//min(c)
        desc = (f,d,c.tolist(),int(peak),budget)
        if R>best_r[0]:
            best_r=(int(R),desc)
        if L>best_s[0]:
            best_s=(L,desc)
        for s in range(max(4,max(d)),L+1):
            ub[s]=max(ub[s],int(R))
        hist['profiles with budget for witnesses'] += 1
        base = counts @ c
        keep = base<=budget
        for w in witnesses:
            # At least one present petal order must admit this witness
            # at a cost that fits the remaining budget.
            keep &= np.any((counts>0) & ((base[:,None]+(w-c))<=budget),axis=1)
        # Each exceptional vertex x needs degree at least s+1 in a
        # counterexample, hence at least d_x+1-deg_F(x) incident petal edges.
        for i in range(4):
            need = d[i]+1-adj[i].bit_count()
            if need<=0:
                continue
            # Integer Lagrange lower bounds: cost >= lambda*need
            # + sum of minimum (cost - lambda*w_x) over the actual petals.
            for lam in (2,4,6,9,12):
                red = excess-lam*Z[1<<i]
                rc = np.array([red[ok&(a==j)].min(initial=inf) for j in orders])
                keep &= counts@rc + lam*need <= budget
        for s in range(max(4,max(d)),L+1):
            survive[s] |= keep

print("profile counts",dict(hist),"largest petal-count bound",best_r,
      "largest reduced s bound",best_s)
print("rigorous petal-count upper bounds by reduced s",sorted(ub.items()))
print("layouts of 1..8 petals surviving necessary tests by reduced s",
      [(s,int(row.sum())) for s,row in enumerate(survive) if row.any()])
for r in range(1,9):
    ix=[i for i,t in enumerate(layouts) if len(t)==r]
    print("r",r,"layouts",len(ix),"survive for some s",int(survive[:,ix].any(axis=0).sum()),
          "first examples",[layouts[i] for i in ix if survive[:,i].any()][:8])
```
