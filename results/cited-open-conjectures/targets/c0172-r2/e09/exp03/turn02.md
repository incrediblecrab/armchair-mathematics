```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Minisat22

# Exhaust the same replacement operation at all multiplicities >= 2.
# A universal shell word must work both with no marks and with all marks.
L = "019 089 126 167 179 236 345 356 789".split()
R = "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab".split()
F = [tuple(int(c,16) for c in f) for f in L]
F += [tuple(int(c,16) + 2*(int(c,16)>=8) for c in f) for f in R]
around = defaultdict(list)
N = [set() for _ in range(15)]
for i,t in enumerate(F):
    for a,b in combinations(sorted(t),2):
        around[a,b].append(i)
        N[a].add(b)
        N[b].add(a)

def mask(xs):
    return sum(1 << x for x in set(xs))

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

edges, rims, fm, vm = [], [], [], []
for (a,c),ij in sorted(around.items()):
    if len(ij) != 2:
        continue
    b,d = [next(x for x in F[i] if x not in (a,c)) for i in ij]
    if b == d:
        continue
    q = (a,b,c,d)
    edges.append((a,c))
    rims.append(q)
    fm.append(mask(ij))
    vm.append(mask(q))
assert len(edges) == 26
skip = {mask(edges.index(e) for e in p)
        for p in combinations([(2,6),(3,5),(4,7)],2)}
later = [mask(j for j in range(i+1,len(edges)) if not fm[i]&fm[j])
         for i in range(len(edges))]
def placements(av, h=0, removed=0, ports=0):
    for i in indices(av):
        k, f, v = h|(1<<i), removed|fm[i], ports|vm[i]
        if h and k not in skip:
            yield k,f,v
        yield from placements(av & later[i], k,f,v)

def X(v,c):
    return 1+4*v+c
H = [61+i for i in range(len(edges))]
T = [max(H)+1+i for i in range(len(F))]
G = [max(T)+1+i for i in range(15)]
af, av = (1<<len(F))-1, (1<<15)-1
with Minisat22() as s:
    for v in range(15):
        s.add_clause([X(v,c) for c in range(4)])
        for c,d in combinations(range(4),2):
            s.add_clause([-X(v,c),-X(v,d)])
        for c in range(1,4):
            s.add_clause([-X(v,c)]+[X(i,c-1) for i in range(v)])
    for p,r in zip(H,rims):
        for w in permutations(range(4)):
            s.add_clause([-p]+[-X(v,c) for v,c in zip(r,w)])
    for p,t in zip(T,F):
        for a,b in combinations(t,2):
            for c in range(4):
                s.add_clause([-p,-X(a,c),-X(b,c)])
    for v,p in enumerate(G):
        for S in combinations(range(4),min(3,len(N[v]))-1):
            s.add_clause([-p]+[X(u,c) for u in sorted(N[v]) for c in range(4) if c not in S])

    def profile(w):
        return (mask(i for i,r in enumerate(rims) if len({w[v] for v in r})==4),
                mask(i for i,t in enumerate(F) if len({w[v] for v in t})<3),
                mask(v for v in range(15) if len({w[u] for u in N[v]})<min(3,len(N[v]))))

    cert = []
    words = []
    universal, notuniv = Counter(), Counter()
    unresolved_examples = defaultdict(list)
    largest = (0,None)
    total_markings = 0
    start = monotonic()
    for h,removed,ports in placements((1<<len(edges))-1):
        k = h.bit_count()
        live, outside = af^removed, av^ports
        # Removing a diagonal never changes the open neighborhood of a nonport.
        for j,(rh,bf,bv) in enumerate(cert):
            if not ((rh&h) or (bf&live) or (bv&outside)):
                break
        else:
            req = ([H[i] for i in indices(h)] + [T[i] for i in indices(live)]
                   + [G[i] for i in indices(outside)])
            if not s.solve(assumptions=req):
                notuniv[k] += 1
                if len(unresolved_examples[k])<6:
                    unresolved_examples[k].append(tuple(edges[i] for i in indices(h)))
                continue
            model = set(s.get_model())
            w = tuple(next(c for c in range(4) if X(v,c) in model) for v in range(15))
            rh,bf,bv = profile(w)
            assert not ((rh&h) or (bf&live) or (bv&outside))
            j = len(cert)
            cert.append((rh,bf,bv))
            words.append(w)
        universal[k] += 1
        total_markings += 1 << live.bit_count()
        if k > largest[0]:
            largest = k,(tuple(edges[i] for i in indices(h)),''.join(map(str,words[j])))
    print("holes : universal / no universal shell word")
    for k in sorted(universal.keys()|notuniv.keys()):
        print(k,universal[k],notuniv[k])
    print("Universal placements:",sum(universal.values()),"certified placement-markings:",total_markings)
    print("Distinct verified shell witnesses used:",len(words))
    print("Largest simultaneous placement and witness:",largest)
    print("Examples needing marking-specific search:",dict(unresolved_examples))
    print("Seconds:",round(monotonic()-start,2))
```
