```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache

a, b = (1,1,1,2,3), (1,1,1,2,4)
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

wa, wb = ([sum(w[i] for i in bits(m)) for m in range(32)] for w in (a,b))
masks = [m for m in range(32) if wb[m] >= 4]
rowbit = [tuple((m >> j) & 1 for j in range(5)) for m in range(32)]

def forest(P, hr, hc):
    # A nonisolated connected component of the bag graph stays connected
    # when each bag is expanded. Compute its expanded cycle rank.
    par = list(range(10))
    def root(i):
        while i != par[i]:
            i = par[i]
        return i
    E = U = V = components_merged = 0
    for i in bits(hr):
        h = P[i] & hc
        if not h:
            continue
        if a[i] >= 2 and wb[h] >= 2:
            return False
        U |= 1 << i
        V |= h
        E += a[i]*wb[h]
        for j in bits(h):
            p, q = root(i), root(5+j)
            if p != q:
                par[p] = q
                components_merged += 1
    components = U.bit_count()+V.bit_count()-components_merged
    return E == wa[U]+wb[V]-components

by = defaultdict(list)
raw = forest_total = 0
last = [(s,t,tuple(2*x+3*y for x,y in zip(rowbit[s],rowbit[t])))
        for s,t in product(masks, repeat=2)]
for d in combinations_with_replacement(masks,3):
    prefix = tuple(map(sum, zip(*(rowbit[m] for m in d))))
    perms = sorted(set(permutations(d)))
    for s,t,k in last:
        deg = tuple(x+y for x,y in zip(prefix,k))
        if min(deg) < 4:
            continue
        raw += len(perms)
        P = d+(s,t)
        hr = sum(1<<i for i in range(5) if wb[P[i]]>4)
        hc = sum(1<<j for j in range(5) if deg[j]>4)
        if not forest(P,hr,hc):
            continue
        forest_total += len(perms)
        E = sum(a[i]*wb[P[i]] for i in range(5))
        for p in perms:
            T = p+(s,t)
            h = sum(1<<i for i in range(5) if wb[T[i]]>4)
            by[h,hc,E].append(T)

pairs = Counter()
jobs = []
for k,L in by.items():
    h,c,e = k
    for t,M in by.items():
        g,f,z = t
        if wa[h|g]+wb[c|f] != 9:
            continue
        pairs[e+z] += len(L)*len(M)
        if k <= t:
            jobs.append((k,t))
print("one-direction labelled matrices: semidegrees >=4 / also heavy forest:",
      raw, forest_total)
print("ordered labelled forest-compatible cost-eight pairs by arc count:",sorted(pairs.items()))

weights = a+b
bag = tuple(i for i,w in enumerate(weights) for _ in range(w))
bagmask = [sum(1<<v for v in range(17) if bag[v]==i) for i in range(10)]
full = (1<<17)-1
triples = [sum(1<<i for i in s) for s in combinations(range(17),3)]
def graph(P,Q):
    # P encodes left -> right. Q encodes right -> left, stored transposed.
    rows = [sum(bagmask[5+j] for j in bits(m)) for m in P]
    rows += [sum(bagmask[i] for i in range(5) if Q[i]>>j&1) for j in range(5)]
    return [rows[i] for i in bag]
def transpose(A):
    return [sum(1<<u for u,m in enumerate(A) if m>>v&1) for v in range(17)]
def reach(A,u,alive):
    seen = todo = 1<<u
    while todo:
        z = todo & -todo
        todo ^= z
        more = A[z.bit_length()-1] & alive & ~seen
        todo |= more
        seen |= more
    return seen
def check(P,Q):
    A = graph(P,Q)
    T = transpose(A)
    for S in triples:
        alive = full^S
        u = (alive & -alive).bit_length()-1
        if reach(A,u,alive)!=alive or reach(T,u,alive)!=alive:
            return False
    for i in range(10):
        u = next(bits(bagmask[i]))
        if A[u].bit_count()==4:
            continue
        for j in range(10):
            v = next(bits(bagmask[j]))
            if not (A[u]>>v&1) or T[v].bit_count()==4:
                continue
            A[u] ^= 1<<v
            uv = (1<<u)|(1<<v)
            ok = any(not (reach(A,u,full^S)>>v&1) for S in triples if not S&uv)
            A[u] ^= 1<<v
            if not ok:
                return False
    return True

# Print actual distinct seeds, not merely high-endpoint profiles.
import random
rng = random.Random(4)
rng.shuffle(jobs)
jobs.sort(key=lambda J: (abs(J[0][2]+J[1][2]-74),))
found = []
tested = set()
for k,t in jobs:
    for _ in range(3):
        P,Q = rng.choice(by[k]),rng.choice(by[t])
        if (P,Q) in tested:
            continue
        tested.add((P,Q))
        if check(P,Q):
            A = graph(P,Q)
            T = transpose(A)
            defects = [i for i in range(17) if A[i].bit_count()==T[i].bit_count()==4]
            found.append((P,Q))
            print("certified seed: P,Q,arcs,defects =", P,Q,sum(map(int.bit_count,A)),defects)
    if len(found)>=5 or len(tested)>=500:
        break
print("seed probes / certified:",len(tested),len(found))
```
