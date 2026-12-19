```python
from itertools import combinations, permutations, product
from random import Random
from collections import Counter
from functools import lru_cache

rng = Random(14030703)
V = range(7)
F = 127
G = 7  # gates 0,1,2
bits = [tuple(i for i in V if m >> i & 1) for m in range(128)]
pc = [len(z) for z in bits]
lo = [(m & -m).bit_length()-1 for m in range(128)]
rest = [m & (m-1) for m in range(128)]
choices = [tuple(m for m in range(128) if not (m >> i & 1)
                 and pc[m] == 3-(i < 3)) for i in V]
seed = (24,96,96,19,13,25,26)
assert all(seed[i] in choices[i] for i in V)

@lru_cache(maxsize=24000)
def assess(a):
    pred = [sum(1 << i for i in V if a[i] >> j & 1) for j in V]
    d = tuple(4-pc[m] for m in pred)
    if min(d) < 0:
        return
    pos = sum(1 << j for j in V if d[j])
    out, inc = [0]*128, [0]*128
    demand = {}
    for u in range(1,128):
        i, v = lo[u], rest[u]
        out[u] = out[v] | a[i]
        if pc[out[u] & (F^u)] + pc[u & G] < 3:
            return
        inc[u] = inc[v] | pred[i]
        r = 3-pc[inc[u] & (F^u)]
        if r > 0:
            s = u & pos
            demand[s] = max(demand.get(s,0),r)
    # Quotas use distinct opposite-shore vertices, not arc multiplicities.
    # Dropping an implied quota preserves feasibility even after removing an arc.
    Q = []
    for s,r in sorted(demand.items(), key=lambda z:(pc[z[0]],-z[1],z[0])):
        if sum(d[j] for j in bits[s]) < r:
            return
        if not any((t & s)==t and k >= r for t,k in Q):
            Q.append((s,r))
    W = []
    for s,r in Q:
        z = bits[s]
        E = sum(d[j] for j in z)
        if E-1 > min(4,len(z))*(r-1):
            continue
        eligible = sum(1 << j for j in z
                       if all(d[i]-(i==j) <= r-1 for i in z))
        if eligible:
            W.append((eligible, r if E==r else r-1))
    # Upper bound on how many distinct heavy arcs can be witnessed on this shore:
    # bipartite allocation from quota capacities to eligible head capacities.
    slots = [j for j in V for _ in range(d[j])]
    allowed = [[i for i,j in enumerate(slots) if s >> j & 1]
               for s,b in W for _ in range(b)]
    matched = [-1]*10
    def augment(k,seen):
        for i in allowed[k]:
            if i not in seen:
                seen.add(i)
                if matched[i]<0 or augment(matched[i],seen):
                    matched[i]=k
                    return True
        return False
    ub = sum(augment(k,set()) for k in range(len(allowed)))
    score = (ub, len(W), sum(b for _,b in W), len(Q))
    return score, d, tuple(Q)

def mutate(a):
    b = list(a)
    for _ in range(rng.choice((1,1,1,2,2,3,4))):
        i = rng.randrange(7)
        if rng.randrange(5):
            old = rng.choice(bits[b[i]])
            new = rng.choice(bits[F ^ (b[i] | (1 << i))])
            b[i] ^= (1<<old) | (1<<new)
        else:
            b[i] = rng.choice(choices[i])
    return tuple(b)

assert assess(seed)
pool = {seed}
hist = Counter()
for restart in range(600):
    cur = seed if restart%5==0 else (
        rng.choice(sorted(pool)) if restart%5 in (1,2) and len(pool)<1000 else
        tuple(rng.choice(c) for c in choices))
    f = assess(cur)
    for step in range(120):
        a = mutate(cur)
        g = assess(a)
        if g is None:
            if f is None and rng.random()<0.45:
                cur = a
            continue
        hist[g[0][0]] += 1
        if g[0][0]>=2:
            pool.add(a)
        if f is None or g[0]>=f[0] or rng.random() < (0.32 if step<50 else 0.09):
            cur,f = a,g

# Quotient out relabelings of the effective heavy-completion problem.
# Gate names do not affect these quotas once both fans hold.
@lru_cache(maxsize=None)
def maps(d):
    groups = [tuple(i for i in V if d[i]==v) for v in sorted(set(d))]
    return tuple(tuple(i for p in ps for i in p)
                 for ps in product(*(permutations(z) for z in groups)))
def key(a):
    _,d,Q=assess(a)
    qs=min(tuple(sorted((sum(1<<j for j,i in enumerate(p) if s>>i&1),r)
                        for s,r in Q)) for p in maps(d))
    return tuple(sorted(d)),qs

ranked = sorted(pool,key=lambda a:(assess(a)[0],a),reverse=True)
selected=[seed]
seen={key(seed)}
for a in ranked:
    h=key(a)
    if h not in seen:
        seen.add(h)
        selected.append(a)
        if len(selected)==31:
            break
print("valid proposal visits by one-shore criticality upper bound:",sorted(hist.items()))
print("pool size:",len(pool),"selected:",len(selected))
print("0 is the supplied triangle. Rows are seven outgoing-neighbor bitmasks.")
for i,a in enumerate(selected):
    print(i,a,assess(a)[0],assess(a)[1])
```
