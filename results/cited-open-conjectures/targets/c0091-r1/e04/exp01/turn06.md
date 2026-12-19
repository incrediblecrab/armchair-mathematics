```python
from itertools import product, permutations

# Independently audit the sole exceptional cap pair in natural vertex labels.
# No SAT solver, kernel enumeration, or signature code from the census.
cycle = [(i, (i+1) % 5) for i in range(5)]
cap = [(0,1), (0,4),(4,2), (0,5),(5,3), (1,6),(6,2),
       (1,7),(7,3), (2,8),(8,3)]
T = (4,5,6,7,8)

def adjacency(n, edges):
    A = [[] for _ in range(n)]
    for u,v in edges:
        A[u].append(v)
        A[v].append(u)
    return A

def norm(word):
    labels = {}
    return tuple(labels.setdefault(x,len(labels)) for x in word)

def states(n, E, ports):
    A = adjacency(n,E)
    S = set()
    for tail in product(range(4), repeat=n-1):
        c = (0,)+tail
        if any(c[u]==c[v] for u,v in E):
            continue
        if any(len({c[w] for w in s})!=2 for s in A if len(s)==3):
            continue
        choices = [[x for x in range(4) if x!=c[t] and
                    len({x, *(c[w] for w in A[t])})==2] for t in ports]
        for ext in product(*choices):
            S.add(norm(z for t,x in zip(ports,ext) for z in (c[t],x)))
    return S

P = states(5,cycle,range(5))
C = states(9,cap,T)
print("four-colour boundary orbits: pentagon, exceptional cap",len(P),len(C))

def joined(p):
    return cap + [(9+a,9+b) for a,b in cycle] + [(9+i,t) for i,t in enumerate(p)]

def direct(p,limit):
    E = joined(p)
    A = adjacency(14,E)
    assert all(len(s)==len(set(s))==3 for s in A)
    order = []
    while len(order)<14:
        v = max(set(range(14))-set(order), key=lambda v:
                (sum(w in order for w in A[v]),
                 sum(all(z==v or z in order for z in A[w]) for w in A[v]), -v))
        order.append(v)
    before = [[w for w in A[v] if order.index(w)<i] for i,v in enumerate(order)]
    close = [[] for _ in order]
    for s in A:
        close[max(order.index(w) for w in s)].append(tuple(s))
    c = [-1]*14
    profile = [0]*15
    def rec(i,used):
        profile[i] += 1
        if i==14:
            return
        v = order[i]
        for h in range(min(limit,used+1)):
            if any(c[w]==h for w in before[i]):
                continue
            c[v]=h
            if all(len({c[x],c[y],c[z]})==2 for x,y,z in close[i]):
                rec(i+1,max(used,h+1))
    rec(0,0)
    return order,profile

bad = []
for r in permutations(T[1:]):
    p = (4,)+r
    if p[1]>p[-1]:
        continue
    idx = [p.index(t) for t in T]
    opposite = {norm(y for i in idx for y in (s[2*i+1],s[2*i])) for s in P}
    common = len(C & opposite)
    _, bounded = direct(p,4)
    assert bool(bounded[-1])==bool(common)
    print("cyclic order / shared boundary orbits / four-colourings modulo palette",
          p,common,bounded[-1])
    if not common:
        order,unbounded = direct(p,14)
        print("unrestricted restricted-growth enumeration: vertex order",order,
              "counts by depth",unbounded)
        assert unbounded[-1]==0
        bad.append(p)
assert bad==[(4,5,6,7,8),(4,5,8,6,7)]
# Swapping 0 and 1 in the kernel interchanges these two cyclic closures.
f = [1,0,2,3,6,7,4,5,8]+[9+(i+3)%5 for i in range(5)]
assert sorted(f)==list(range(14))
assert {tuple(sorted((f[u],f[v]))) for u,v in joined(bad[0])} == {
    tuple(sorted(e)) for e in joined(bad[1])}
print("20 failed terminal bijections = 2 dihedral classes = 1 unlabelled graph")
```
