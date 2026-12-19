```python
from collections import Counter
from functools import lru_cache
from itertools import product

m, h, n = 7, 5, 35
full = 31
majority = 369098752

def rr(a, j):
    return ((a << j) | (a >> (5-j))) & full

# The signature at x depends only on the two physical fibres x and x+1.
# Retain every witness in two designated columns, not just a chosen list
# of generators. Discarding other columns gives a lower-bound construction.
def solve(d):
    cols = (0,d)
    fibres = sorted({z for x in cols for z in (x,(x+1)%m)})
    ix = {x:i for i,x in enumerate(fibres)}
    adj = [a & rr(a,4) for a in range(32)]
    skip = [a & rr(a,3) for a in range(32)]
    mult = 1 << (n-5*len(fibres))
    def rot(p,j):
        return rr(p & 31,j) | (rr(p >> 5,j) << 5)
    orb = [tuple(sorted({rot(p,j) for j in range(5)})) for p in range(1024)]
    raw = Counter()
    for local in product(range(32),repeat=len(fibres)):
        p = sum((adj[local[ix[x]]] & skip[local[ix[(x+1)%m]]]) << (5*i)
                for i,x in enumerate(cols))
        raw[p] += mult
    assert sum(raw.values()) == 1 << n
    reps = sorted({orb[p][0] for p in raw if all(p&q for q in orb[p])})
    weights = [sum(raw[q] for q in orb[p]) for p in reps]
    N = len(reps)
    graph = [sum(1<<j for j,q in enumerate(reps)
                 if i != j and all(p & t for t in orb[q])) for i,p in enumerate(reps)]

    # Remove false twins at the same time and add true-twin weights:
    # grouping is by identical CLOSED neighbourhood, hence all members
    # of each actual merged class can be taken simultaneously.
    twins = {}
    for i,adjacent in enumerate(graph):
        twins.setdefault(adjacent | (1<<i),[]).append(i)
    groups = list(twins.values())
    g = [sum(1<<j for j,H in enumerate(groups)
             if i!=j and (graph[G[0]] >> H[0])&1) for i,G in enumerate(groups)]
    w = [sum(weights[t] for t in G) for G in groups]
    size = len(g)
    allv = (1<<size)-1

    def bits(s):
        while s:
            b = s & -s
            yield b.bit_length()-1
            s ^= b

    # An exactly integral clique upper bound: greedily cover the residual
    # weights with independent sets of the compatibility graph.
    @lru_cache(maxsize=16384)
    def bound(s):
        z = w.copy()
        value = 0
        while s:
            t = s
            block = []
            while t:
                i = min(bits(t),key=lambda j: ((g[j]&t).bit_count(),-z[j]))
                block.append(i)
                t &= ~((1<<i)|g[i])
            cost = min(z[i] for i in block)
            value += cost
            for i in block:
                z[i] -= cost
                if not z[i]:
                    s ^= 1<<i
        return value

    seed = sum(1<<i for i,G in enumerate(groups)
               if any((reps[t]&31).bit_count() >= 3 for t in G))
    assert all((seed ^ (1<<i)) & ~g[i] == 0 for i in bits(seed))
    best = sum(w[i] for i in bits(seed))
    assert best >= majority
    witness = seed
    nodes = 0

    def visit(s, chosen, score):
        nonlocal best,witness,nodes
        nodes += 1
        force = sum(1<<i for i in bits(s) if (s & ~g[i]) == 1<<i)
        if force:
            chosen |= force
            score += sum(w[i] for i in bits(force))
            s ^= force
        if score > best:
            best,witness = score,chosen
        if not s or score+bound(s) <= best:
            return
        i = max(bits(s),key=lambda j: min(w[j],sum(w[t] for t in bits(s & ~g[j] & ~(1<<j)))))
        b = 1<<i
        visit(s & g[i],chosen|b,score+w[i])
        visit(s ^ b,chosen,score)

    visit(allv,0,0)
    selected = sorted(reps[t] for i in bits(witness) for t in groups[i])
    assert sum(raw[q] for p in selected for q in orb[p]) == best
    assert all(all(p&t for t in orb[q]) for p in selected for q in selected)
    print("n=35 retained witness columns",cols,"eligible orbits",N,
          "closed-neighbourhood classes",size,"search nodes",nodes,
          "exact two-column optimum",best,"majority",majority,flush=True)
    if best > majority:
        print("selected orbit reps (five low bits for column 0)",selected,flush=True)

for d in (1,2,3):
    solve(d)
```
