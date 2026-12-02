```python
from itertools import combinations, product
from functools import lru_cache

V = tuple("".join(p) for p in combinations("12345", 2))
a,b,c,d = map(V.index, ("12","34","13","24"))
edges = [(i,j) for i,j in combinations(range(10), 2)
         if not (set(V[i]) & set(V[j])) and {i,j} not in ({a,b},{c,d})]
assert len(edges) == 13
ports = tuple(product(range(4), repeat=2))  # port code = 2*black + monochromatic degree
def ok(x,y):
    return x//2 != y//2 or x%2 == y%2 == 0

orders = {"A": (a,b,c,d), "B": (a,c,b,d)}
records = {t:set() for t in orders}
valid = balanced = 0
for mask in range(1024):
    col = [(mask >> i) & 1 for i in range(10)]
    deg = [0]*10
    for i,j in edges:
        if col[i] == col[j]:
            deg[i] += 1
            deg[j] += 1
    if max(deg) > 1:
        continue
    D = 2*sum(col)-10
    valid += 1
    balanced += D == 0
    code = [2*x+y for x,y in zip(col,deg)]
    for t,(i,j,k,l) in orders.items():
        records[t].add((4*code[i]+code[j], 4*code[k]+code[l], D))

join = {t:{(p,s,w) for p,q,w in rows for s in range(16)
           if all(ok(x,y) for x,y in zip(ports[q],ports[s]))}
        for t,rows in records.items()}
forbidden = sum(w == 0 and
                tuple(z//2 for z in ports[p]+ports[q]) in ((1,1,0,0),(0,0,1,1))
                for p,q,w in records["B"])
print("vertex order:", V, "valid masks:", valid, "balanced:", balanced,
      "records A,B:", [len(records[t]) for t in "AB"], "forbidden B records:", forbidden)

# Bit D+K in state p records an attainable signed difference for a suffix.
# Clipping discards witnesses only. With K=10*(m+n) there is no clipping.
def close(t,K):
    v = [0]*16
    for p,q,w in records[t]:
        if abs(w) <= K and ok(*ports[q]):
            v[p] |= 1 << (w+K)
    return tuple(v)

@lru_cache(None)
def prepend(t,K,v):
    out = [0]*16
    lim = (1 << (2*K+1))-1
    for p,s,w in join[t]:
        z = v[s]
        out[p] |= ((z << w) & lim) if w >= 0 else z >> -w
    return tuple(out)

def root_table(v,K):
    table = []
    for r,h in product(range(2), repeat=2):
        bits = 0
        for p,(x,y) in enumerate(ports):
            same = [z for z in (x,y) if z//2 == r]
            if len(same)+(r==h) <= 1 and all(z%2 == 0 for z in same):
                bits |= v[p]
        table.append(frozenset(i-K+2*r-1 for i in range(2*K+1) if bits >> i & 1))
    return tuple(table)  # indexed by 2*r+h; includes the root weight

def plus(X,Y):
    return {x+y for x in X for y in Y}

def assemble(P):
    branch = {}
    for h,t in product(range(2), repeat=2):
        weights = set()
        for r,s in product(range(2), repeat=2):
            if (r==h)+(s==h)+(t==h) <= 1:
                weights.update(x+2*h-1 for x in plus(P[2*r+h],P[2*s+h]))
        branch[h,t] = weights  # includes the hub
    total = set()
    for tri in product(range(2), repeat=3):
        for hubs in product(range(2), repeat=3):
            if any((tri[i]==tri[i-1])+(tri[i]==tri[(i+1)%3])+(tri[i]==hubs[i]) > 1
                   for i in range(3)):
                continue
            weights = {2*sum(tri)-3}
            for h,t in zip(hubs,tri):
                weights = plus(weights,branch[h,t])
            total.update(weights)
    return sorted(total)

v = prepend("A",20,close("B",20))
P = root_table(v,20)
print("exact (1,1), root tables:", list(map(sorted,P)),
      "six-arm whole-graph support:", assemble(P))

def orbit(v,t,K):
    seen = {}
    while v not in seen:
        seen[v] = len(seen)
        v = prepend(t,K,v)
    return tuple(seen), (seen[v],len(seen)-seen[v])  # preperiod, period

def common(tables):
    return tuple(frozenset.intersection(*column) for column in zip(*tables))

for K in (0,2,4,8):
    Bs,bc = orbit(close("B",K),"B",K)
    As,ac = orbit(close("A",K),"A",K)
    mixed = set()
    cycles = []
    for v in Bs:
        seq,cycle = orbit(prepend("A",K,v),"A",K)
        cycles.append(cycle)
        mixed.update(root_table(u,K) for u in seq)
    alltypes = mixed | {root_table(v,K) for v in Bs+As}
    print("K",K,"B+, A+ orbits:",bc,ac,"A+ after B+ orbits:",cycles)
    for name,tables in (("positive runs",mixed),("including single runs",alltypes)):
        P = common(tables)
        sums = assemble(P)
        print(name, "distinct root tables:",len(tables),"intersection:",list(map(sorted,P)),
              "universal near-zero totals:",[w for w in sums if abs(w)<=2])
```
