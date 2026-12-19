```python
from itertools import combinations, product
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Compress the 32 interval certificates to four: split only on face 0
# (even lower square, bottom) and face 18 (tooth, top).
P = IDPool()
s = Solver(name='g4')
def clause(*xs):
    s.add_clause(list(xs))
def equal(x, y, gate=None):
    for a,b in zip(x,y):
        pre = [] if gate is None else [gate]
        clause(*pre,-a,b)
        clause(*pre,a,-b)

faces = []
adj = [set() for _ in range(16)]
for k,q in enumerate([(0,3,4,1),(1,4,5,2),(3,6,7,4),(4,7,8,5),(2,5,10,9)]):
    for i in range(4):
        tri = (q[i],q[(i+1)%4],11+k)
        faces.append(tri)
        for a,b in combinations(tri,2):
            adj[a].add(b)
            adj[b].add(a)

X = {}
for b,t in product(range(2),repeat=2):
    x = X[b,t] = [[P.id() for _ in range(4)] for _ in range(16)]
    for row in x:
        clause(*row)
        for a,d in combinations(row,2):
            clause(-a,-d)
    for v,c in enumerate((0,1,0)):
        clause(x[v][c])
    equal(x[6],x[8])
    for c in range(4):
        clause(-x[6][c],-x[7][c])
    extra = [[[] for _ in range(4)] for _ in x]
    lo = ({0} if b else set()) | ({18} if t else set())
    hi = set(range(20))-({0,18}-lo)
    for j in hi:
        tri = faces[j]
        for c in range(4):
            for v,w in combinations(tri,2):
                clause(-x[v][c],-x[w][c])
            if j in lo:
                m = P.id()
                for v in tri:
                    clause(-m,-x[v][c])
                    extra[v][c].append(m)
                clause(m,*(x[v][c] for v in tri))
    for v in range(16):
        for c,d in combinations(range(4),2):
            clause(*(x[w][h] for w in adj[v] for h in (c,d)),
                   *extra[v][c],*extra[v][d])

# Prefer a readable certificate: the tooth-top choice changes only its
# right tip. Minimize how many vertices change with the face-0 choice.
changed = [P.id() for _ in range(16)]
same_hubs = P.id()
same_ends = P.id()
for (b,t),x in X.items():
    for v in range(16):
        if not t and v!=10:
            equal(x[v],X[b,1][v])
        if not b:
            equal(x[v],X[1,t][v],changed[v])
        if v>=11:
            clause(-same_hubs,x[v][3])
        if v<3:
            equal(x[v],x[v+6],-same_ends)

for k in range(17):
    gate = P.id()
    for cl in CardEnc.atmost(changed,bound=k,vpool=P).clauses:
        clause(-gate,*cl)
    if s.solve(assumptions=[gate]):
        break
else:
    raise AssertionError('No joint certificate with those readability restrictions')
for prefs in ([same_ends,same_hubs],[same_ends],[same_hubs],[]):
    if s.solve(assumptions=[gate]+prefs):
        break
sol = set(s.get_model())
print('minimum face-0-dependent vertices under template restrictions:',k)
for (b,t),x in sorted(X.items()):
    w = tuple(next(c for c in range(4) if row[c] in sol) for row in x)
    lo = ({0} if b else set()) | ({18} if t else set())
    bad = [j for j,tri in enumerate(faces) if len({w[v] for v in tri})!=3]
    assert set(bad)<=({0,18}-lo)
    seen = [{w[u] for u in ns} for ns in adj]
    short = [v for v in range(16) if len(seen[v])<3]
    for j in lo:
        tri = faces[j]
        c, = set(range(4))-{w[v] for v in tri}
        for v in tri:
            seen[v].add(c)
    assert min(map(len,seen))>=3 and w[:3]==(0,1,0) and w[6]==w[8]!=w[7]
    print('bits',b,t,'colors',''.join(map(str,w)),
          'nonrainbow faces',bad,'short before required insertions',short,
          'neighbor color counts',''.join(str(len(z)) for z in seen),
          'right triple',w[6:9])
print('verified intervals:',4,'masks per interval:',2**18,'total:',4*2**18)
```
