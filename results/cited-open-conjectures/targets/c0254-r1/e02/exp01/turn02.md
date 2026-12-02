```python
import itertools as it
import json
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

src = Path("/tmp/quasi-arm-i1yzihw4/seeds.json")
data = json.loads(src.read_text())

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def port(g):
    p, = (i for i, row in enumerate(g) if row.bit_count() == 2)
    return p

def connected(g):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        add = g[b.bit_length()-1] & ~seen
        todo |= add
        seen |= add
    return seen.bit_count() == len(g)

def delete(g, v):
    lo = (1 << v) - 1
    return tuple((row & lo) | ((row >> (v+1)) << v)
                 for i, row in enumerate(g) if i != v)

@lru_cache(None)
def planes(n):
    full = (1 << (1 << n)) - 1
    return full, tuple((full // ((1 << (1 << i)) + 1)) << (1 << i)
                       for i in range(n))

def descriptors(h, terms):
    full, M = planes(len(h))
    ok = full
    for v, row in enumerate(h):
        for a,b in it.combinations(bits(row), 2):
            ok &= (M[v] | M[a] | M[b]) & ~(M[v] & M[a] & M[b])
    out = set()
    for m in bits(ok):
        states = []
        for v in terms:
            c = (m >> v) & 1
            same = h[v] & (m if c else ~m)
            states.append((c, not same))
        out.add((2*m.bit_count() - len(h), *states))
    return out

# Child mode 0,1,2,3 = O,S at a black terminal, then O,S at a white one.
def mode(c, same):
    return 2*(1-c) + same

@lru_cache(None)
def kernel(desc):
    T = set()
    for w, (c,free), (a,afree), (b,bfree) in desc:
        if c and not free:
            continue
        for i,j in it.product(range(1+afree), range(1+bfree)):
            T.add((c, mode(a,i), mode(b,j), w))
    return tuple(sorted(T))

single = tuple(sorted((c,mode(c,i),mode(c,j),2*c-1)
                      for c,i,j in it.product(range(2),repeat=3) if c+i+j <= 1))
kernels = {(1,single): ((0,),0,0,0)}
for ns, gs in sorted(data["cubes"].items(), key=lambda item:int(item[0])):
    n = int(ns)
    good = skip = 0
    for g in gs:
        for v in range(n):
            h = delete(g,v)
            if not connected(h):
                skip += 1
                continue
            terminals = tuple(i for i,row in enumerate(h) if row.bit_count()==2)
            assert len(terminals)==3
            good += 1
            desc = descriptors(h, terminals)
            for i,j,k in it.permutations(range(3)):
                perm = tuple(sorted((x[0],x[i+1],x[j+1],x[k+1]) for x in desc))
                T = kernel(perm)
                kernels.setdefault((len(h),T), (h,terminals[i],terminals[j],terminals[k]))
    print("cubic order, graphs, connected deletions, disconnected deletions, ordered kernels:",
          n,len(gs),good,skip,sum(d==n-1 for d,T in kernels))

def attach(template,g,h):
    block,r,a,b = template
    x,y = len(block),len(block)+len(g)
    out = list(block) + [row << x for row in g] + [row << y for row in h]
    for v,u in [(a,x+port(g)),(b,y+port(h))]:
        out[v] |= 1 << u
        out[u] |= 1 << v
    assert port(out)==r
    return tuple(out)

@lru_cache(None)
def signed(P):
    return (*P, *(frozenset(-x for x in A) for A in P))

@lru_cache(None)
def plus(A,B):
    return frozenset(a+b for a in A for b in B)

def combine(T,P,Q):
    L,R = signed(P),signed(Q)
    out = [set(),set()]
    for c,i,j,w in T:
        out[c].update(w+t for t in plus(L[i],R[j]))
    return tuple(map(frozenset,out))

def sub(P,Q):
    return P[0] <= Q[0] and P[1] <= Q[1]

def show(P):
    return tuple(tuple(sorted(x)) for x in P)

seeds = defaultdict(dict)
for o,s,g in data["profiles"]:
    seeds[len(g)][frozenset(o),frozenset(s)] = tuple(g)
K = defaultdict(list)
for (d,T), template in kernels.items():
    K[d].append((T,template))

F = {}
by_n = defaultdict(list)
tested = 0
closed = False
for n in range(5,152,2):
    candidates = {P:("seed",g) for P,g in seeds[n].items()}
    for d, rules in K.items():
        for l in list(by_n):
            r = n-d-l
            if r not in by_n:
                continue
            for P,Q in it.product(by_n[l],by_n[r]):
                for T,template in rules:
                    R = combine(T,P,Q)
                    candidates.setdefault(R,("join",template,P,Q))
                    tested += 1
    keep = [P for P in candidates if not any(sub(Q,P) for Q in F)
            and not any(Q!=P and sub(Q,P) for Q in candidates)]
    for P in sorted(keep,key=show):
        recipe = candidates[P]
        F[P] = (recipe[1] if recipe[0]=="seed" else
                attach(recipe[1],F[recipe[2]],F[recipe[3]]))
        assert len(F[P])==n
        by_n[n].append(P)
        print("new undominated arm:",n,show(P))
    if n >= 13 and n >= 2*max(by_n)+max(K):
        closed = True
        break
print("processed through order, kernel/pair evaluations, closed:",n,tested,closed)

targets = {-2,0,2}
def hub_support(tri):
    vals = set()
    for choice in (-1,0,1,2):
        A,B,C = (P[int(i==choice)] for i,P in enumerate(tri))
        vals.update(1+t+z for t in plus(A,B) for z in C)
    return vals

def hub_graph(gs):
    out = [0]
    for g in gs:
        x = len(out)
        out.extend(row << x for row in g)
        p = x+port(g)
        out[0] |= 1 << p
        out[p] |= 1
    assert connected(out) and all(row.bit_count()==3 for row in out)
    assert all(not(row >> i & 1) and all(out[j] >> i & 1 for j in bits(row))
               for i,row in enumerate(out))
    return out

def edgelist(g):
    return [(v,u) for v,row in enumerate(g) for u in bits(row) if v<u]

stats = Counter()
for tri in it.combinations_with_replacement(F,3):
    vals = hub_support(tri)
    hit = tuple(sorted(vals & targets))
    stats[hit] += 1
    if len(F)<=8:
        print("triple (frontier indices), exact D with black hub:",
              [list(F).index(P) for P in tri], sorted(vals))
    if not hit:
        g = hub_graph([F[P] for P in tri])
        print("SURVIVOR n, profile indices, edges:",len(g),
              [list(F).index(P) for P in tri],edgelist(g))
        (src.parent/"candidate.json").write_text(json.dumps(g))
        break
print("black-hub target intersections and triple counts:",dict(stats))
(src.parent/"closure.json").write_text(json.dumps({
    "front":[[sorted(o),sorted(s),g] for (o,s),g in F.items()],
    "rules":[[d,T,template] for (d,T),template in kernels.items()],
    "closed":closed
}))
```
