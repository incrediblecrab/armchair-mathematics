```python
from collections import Counter
from functools import cache
from math import gcd
from random import Random

seed = [(0,2),(2,4),(4,6),(6,8),(8,10),(0,4),(0,6),(0,8)]
arcs = [(1,3),(3,5),(5,7),(7,9),(1,9)]
z = (0,)*8
E = [tuple(int(i == j) for i in range(8)) for j in range(8)]

@cache
def p(i,j):
    if i > j:
        return p(j,i)
    if j == i+1 or (i,j) == (0,10):
        return {z:1}
    if (i,j) in seed:
        return {E[seed.index((i,j))]:1}
    k = next(k for k,(a,b) in enumerate(seed) if i<a<j<b or a<i<b<j)
    a,b = seed[k]
    out = Counter()
    for P,Q in [(p(i,a),p(j,b)), (p(i,b),p(j,a))]:
        for u,c in P.items():
            for v,d in Q.items():
                out[tuple(x+y-t for x,y,t in zip(u,v,E[k]))] += c*d
    return dict(out)

F = [p(*arc) for arc in arcs]
for arc,f in zip(arcs,F):
    lo = tuple(min(u[j] for u in f) for j in range(8))
    def numerator_term(u,c):
        return (str(c) if c != 1 else '') + ''.join(
            chr(97+j)*(v-lo[j]) for j,v in enumerate(u)) or '1'
    print(arc, 'shift', lo, 'numerator', '+'.join(numerator_term(u,c) for u,c in sorted(f.items())))

# Favor vertices with many distinct deficit-one moves, without selecting on
# coefficient signs. Require 16 different tuples of maximizing monomials.
rng = Random(821106)
options = {}
for _ in range(4096):
    w = tuple(rng.randint(-2,2) for _ in range(8))
    if gcd(*w) != 1:
        continue
    vertex, moves = [], Counter()
    for f in F:
        scores = {u:sum(a*b for a,b in zip(u,w)) for u in f}
        top = max(scores.values())
        leaders = [u for u,s in scores.items() if s == top]
        if len(leaders) != 1:
            break
        v, = leaders
        assert f[v] == 1
        vertex.append(v)
        for u,s in scores.items():
            if 1 <= top-s <= 2:
                moves[(top-s,tuple(a-b for a,b in zip(u,v)))] += 1
    else:
        rank = (sum(d==1 for d,u in moves), sum(d==2 for d,u in moves),
                sum(n-1 for (d,u),n in moves.items() if d==1), w)
        V = tuple(vertex)
        if V not in options or rank > options[V]:
            options[V] = rank

chosen = sorted(options.values(), reverse=True)[:16]
assert len(chosen) == 16
weights = [r[-1] for r in chosen]
print('weights =', weights)

radix = 257
unit = [radix**i for i in range(8)]
def pack(u):
    return sum(a*b for a,b in zip(u,unit))
assert max(max(u[j] for u in f)-min(u[j] for u in f)
           for f in F for j in range(8))*6+2 < radix//2

total = 0
for k,w in enumerate(weights):
    steps = set()
    for f in F:
        scores = {u:sum(a*b for a,b in zip(w,u)) for u in f}
        v = max(f,key=scores.get)
        steps.update((scores[v]-s,pack(u)-pack(v)) for u,s in scores.items()
                     if 1 <= scores[v]-s <= 6)
    layers = [{0}] + [set() for _ in range(6)]
    for d in range(1,7):
        for cost,du in steps:
            if cost <= d:
                layers[d].update(a+du for a in layers[d-cost])
    S = set.union(*layers)
    counts = [sum(a+2*e in S for a in S) for e in unit]
    missing = sum(a+e not in S for e in unit for a in S if a+2*e in S)
    print(k, 'offsets', len(S), 'eventually occupied flank pairs by direction', counts,
          'missing centers', missing)
    total += sum(counts)
print('polynomial comparisons across five rotations:', 5*total)
```
