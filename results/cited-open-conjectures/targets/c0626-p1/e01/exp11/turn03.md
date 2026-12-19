```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, prod
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

E = list(combinations(range(6), 2))
def coefficient_table(caps):
    a = [1]
    for c in caps:
        a = [sum(a[max(0, j-c):j+1]) for j in range(len(a)+c)]
    return a

ways3 = coefficient_table([2]*3)
ways15 = coefficient_table([2]*15)
I = [i for i,(a,b) in enumerate(E) if b != 5 and (a,b) != (0,1)]
stars = [E.index((a,5)) for a in range(5)]
seeds = defaultdict(list)
for z in product(range(3), repeat=9):
    x = [0]*15
    for i,n in zip(I,z):
        x[i] = n
    x[0] = -sum(z)%3
    d = [0]*6
    for (a,b),n in zip(E,x):
        d[a] += n
        d[b] += n
    for a,i in enumerate(stars):
        n = -d[a]%3
        x[i] = n
        d[a] += n
        d[5] += n
    assert not any(t%3 for t in d)
    s = (12-sum(x)//3,) + tuple((-t//3)%3 for t in d[:3])
    seeds[s].append(tuple(x))
assert sum(map(len,seeds.values())) == 3**9

# To have length at least r, forbid 30-r+1 missing threshold units.
# In this experiment r = 64-3t is 1 mod 3, not 2 mod 3.
sel = {s:31+i for i,s in enumerate(sorted(seeds))}
S = Solver(name='g4')
for i in range(15):
    S.add_clause([-(2*i+2),2*i+1])
for s,xs in seeds.items():
    for x in xs:
        S.add_clause([-sel[s]] + [-(2*i+n) for i,n in enumerate(x) if n])
tot = ITotalizer(lits=list(range(-30,0)), ubound=29, top_id=max(sel.values()))
for cl in tot.cnf.clauses:
    S.add_clause(cl)

@lru_cache(None)
def sigset(p):
    u,c = zip(*p)
    sig = set()
    for a in product(*(range(v+1) for v in u)):
        h = sum(a)
        for b in product(*(range(v+1) for v in c)):
            k = h+sum(b)
            if k <= 12:
                sig.add((k,*((h-a[i]+b[i])%3 for i in range(3))))
    return frozenset(sig.intersection(seeds))

data = []
for p in combinations_with_replacement(list(product(range(3),range(7))),3):
    u,c = zip(*p)
    r = 64-3*(sum(u)+sum(c))
    if 0 <= r <= 30:
        orbit = 6//prod(factorial(n) for n in Counter(p).values())
        w = orbit * prod(ways3[v] for v in c) * ways15[r]
        data.append((p,r,w))
total = sum(w for p,r,w in data)
assert total == coefficient_table([8 if a<3 else 2 for a,b in E])[64]

# A solver miss is not a counterexample. Diagnose selected misses using
# the *complete* decomposition y=3a+x: borrowing a triple is necessary
# exactly at the edges with x_e>r_e. If their stock is positive, decrement
# the corresponding aggregate capacities and test the signature again.
def actual_table(p,rv):
    T = [0]*15
    for i,(u,c) in enumerate(p):
        T[E.index(tuple(j for j in range(3) if j!=i))] = u
        for j in range(3,6):
            v = min(2,c)
            T[E.index((i,j))] = v
            c -= v
    return tuple(T), tuple(3*v+r for v,r in zip(T,rv))

def complete_witness(p,rv):
    T,m = actual_table(p,rv)
    for s,xs in sorted(seeds.items(),reverse=True):
        for x in xs:
            if any(a>b for a,b in zip(x,m)):
                continue
            h = tuple((b-a)//3 for a,b in zip(x,m))
            pp = tuple((h[E.index(tuple(j for j in range(3) if j!=i))],
                        sum(h[E.index((i,j))] for j in range(3,6))) for i in range(3))
            if s not in sigset(pp):
                continue
            u,c = zip(*pp)
            for a in product(*(range(v+1) for v in u)):
                for b in product(*(range(v+1) for v in c)):
                    k = sum(a)
                    if (k+sum(b),*((k-a[i]+b[i])%3 for i in range(3))) != s:
                        continue
                    y = list(x)
                    for i in range(3):
                        y[E.index(tuple(j for j in range(3) if j!=i))] += 3*a[i]
                        left = b[i]
                        for j in range(3,6):
                            e = E.index((i,j))
                            v = min(left,h[e])
                            y[e] += 3*v
                            left -= v
                    d = [sum(n for e,n in zip(E,y) if i in e) for i in range(6)]
                    assert sum(y)==36 and all(v<=w for v,w in zip(y,m))
                    assert all(v%k==0 for v,k in zip(d,(9,9,9,3,3,3)))
                    return m,tuple(y),d
    return m,None,None

stats = defaultdict(Counter)
counts = Counter()
misses = []
start = monotonic()
cover_cache = defaultdict(list)
for p,r,w in sorted(data,key=lambda d:(d[1],d[0]),reverse=True):
    sig = sigset(p)
    if (12,0,0,0) in sig:
        outcome = 'triples'
    elif any(core <= sig for core in cover_cache[r]):
        outcome = 'residual'
    elif monotonic()-start > 185:
        outcome = 'not-tested'
    else:
        assumptions = [-tot.rhs[30-r]] + [sel[s] for s in sorted(sig)]
        S.conf_budget(30000)
        ans = S.solve_limited(assumptions=assumptions)
        if ans is False:
            outcome = 'residual'
            core = set(S.get_core() or [])
            cover_cache[r].append(frozenset(s for s in sig if sel[s] in core))
        elif ans is None:
            outcome = 'budget'
        else:
            outcome = 'restricted-miss'
            model = set(S.get_model())
            rv = [int(2*i+1 in model)+int(2*i+2 in model) for i in range(15)]
            excess = sum(rv)-r
            assert excess>=0
            for i,v in enumerate(rv):
                k = min(v,excess)
                rv[i] -= k
                excess -= k
            assert sum(rv)==r and all(not all(a<=b for a,b in zip(x,rv))
                                     for s in sig for x in seeds[s])
            misses.append((p,r,tuple(rv)))
    counts[outcome] += 1
    stats[r][outcome] += w
print("total",total,"classes",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
for r in sorted(stats):
    print("r",r,dict(stats[r]))
print("provably covered",sum(s['triples']+s['residual'] for s in stats.values()),
      "out of",total,flush=True)
for p,r,rv in misses[:8]:
    print("complete check on restricted miss",p,r,rv,complete_witness(p,rv),flush=True)
S.delete()
tot.delete()
```
