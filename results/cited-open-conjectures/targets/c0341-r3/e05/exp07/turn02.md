```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def host(d, seed):
    rng = Random(seed)
    F = [tuple(range(9)), tuple(reversed(range(9)))]
    moves = []
    for h in range(1, d):
        n = 7*h + 2
        occ = [[] for _ in range(n)]
        for f, face in enumerate(F):
            for i, v in enumerate(face):
                occ[v].append((f, i))
        ys = [v for v in range(n) if len(occ[v]) == 2]
        if seed % 4 == 0 and h > 1:
            ys = [v for v in ys if v >= n-6]
        elif seed % 4 == 1:
            def fresh(v):
                f, i = occ[v][0]
                return sum(len(occ[F[f][(i+j)%9]]) == 2 for j in (-1, 1))
            top = max(map(fresh, ys))
            ys = [v for v in ys if fresh(v) == top]
        y = rng.choice(ys)
        f, i = rng.choice(occ[y])
        face = F[f]
        path = (y,) + tuple(range(n+1, n+7)) + (n,)
        F[f] = face[:i] + (n,) + face[i+1:]
        F.extend([(face[i-1],) + path, (face[(i+1)%9],) + path[::-1]])
        moves.append((y, f))
    adj = [0]*(7*d+2)
    half = {}
    for f, face in enumerate(F):
        for i, u in enumerate(face):
            v = face[(i+1)%9]
            assert (u,v) not in half
            half[u,v] = f,i
            adj[u] |= 1<<v
    cav = []
    for (u,v),(f,i) in half.items():
        g,j = half[v,u]
        if f >= g:
            continue
        p = F[f][i+1:] + F[f][:i+1]
        q = F[g][j+1:] + F[g][:j+1]
        rim = p + q[1:-1]
        if len(set(rim)) == 16:
            sides = tuple(sum(1<<w for w in rim[t::2]) for t in (0,1))
            cav.append(((1<<f)|(1<<g), (u,v), rim, sides))
    return adj, cav, moves

def mis(adj):
    @lru_cache(None)
    def alpha(s):
        if not s:
            return 0
        high = -1
        for v in bits(s):
            t = (adj[v]&s).bit_count()
            if t < 2:
                return 1 + alpha(s & ~(adj[v] | (1<<v)))
            if t > high:
                high, pivot = t, v
        comp = front = s & -s
        while front:
            t = 0
            for v in bits(front):
                t |= adj[v]
            front = t & s & ~comp
            comp |= front
        if comp != s:
            return alpha(comp) + alpha(s ^ comp)
        if high == 2:
            return s.bit_count()//2
        rest = s ^ (1<<pivot)
        return max(alpha(rest), 1+alpha(rest & ~adj[pivot]))
    return alpha

def deletion_cases(adj, edges):
    # Guess exactly which deleted edges have both endpoints selected.
    # After forcing those endpoints, the residual oracle uses ORIGINAL edges.
    cases = []
    post = adj.copy()
    for u,v in edges:
        post[u] &= ~(1<<v)
        post[v] &= ~(1<<u)
    for mask in range(1<<len(edges)):
        forced = 0
        for h in bits(mask):
            u,v = edges[h]
            forced |= (1<<u)|(1<<v)
        if any(post[u]&forced for u in bits(forced)):
            continue
        excluded = forced
        for u in bits(forced):
            excluded |= adj[u]
        cases.append((forced, excluded, forced.bit_count()))
    return cases

def price(alpha, available, cases):
    return max(w + alpha(available & ~ex) for inc,ex,w in cases
               if inc & available == inc)

def direct_relax(adj, pair):
    H = adj.copy()
    for _,(u,v),_,_ in pair:
        H[u] &= ~(1<<v)
        H[v] &= ~(1<<u)
    for _,_,_,(a,b) in pair:
        for u in bits(a):
            H[u] |= b
        for u in bits(b):
            H[u] |= a
    oracle = mis(H)
    a = oracle((1<<len(H))-1)
    oracle.cache_clear()
    return a

stats = {d:Counter() for d in range(4,11)}
examples = []
start = monotonic()
def experiment(d, seed):
    adj,cav,moves = host(d,seed)
    full = (1<<len(adj))-1
    alpha = mis(adj)
    target = 3*d+1
    c = stats[d]
    assert alpha(full) == target
    c["hosts"] += 1
    for _,e,_,sides in cav:
        cases = deletion_cases(adj,[e])
        vals = [price(alpha,full & ~s,cases) for s in sides]
        c["single_good_sides_"+str(sum(a>=target for a in vals))] += 1
    for p,q in combinations(cav,2):
        if p[0] & q[0]:
            continue
        cases = deletion_cases(adj,[p[1],q[1]])
        vals = [price(alpha,full & ~(x|y),cases) for x in p[3] for y in q[3]]
        # Max over the four allowed parity choices = alpha after inserting
        # complete K8,8 across BOTH rims, even crossing/odd-girth-illegal edges.
        best = max(vals)
        if seed == 0 and c["pairs"] < 6:
            assert best == direct_relax(adj,(p,q))
        good = sum(a>=target for a in vals)
        c["pairs"] += 1
        c["pair_good_profiles_"+str(good)] += 1
        c["relaxed_alpha_minus_base_"+str(best-target)] += 1
        if not ((p[3][0]|p[3][1]) & (q[3][0]|q[3][1])):
            c["vertex_disjoint"] += 1
            if not good:
                c["vertex_disjoint_unblocked"] += 1
        if not good and len(examples) < 12:
            examples.append((d,seed,moves,p[1],q[1],vals))
    alpha.cache_clear()

stop = False
for seed in range(128):
    for d in stats:
        if monotonic()-start > 225:
            stop = True
            break
        experiment(d,seed)
    if stop:
        break
for d,c in stats.items():
    print(d,dict(sorted(c.items())))
print("First pairs not blocked by the simultaneous parity relaxation:",examples)
```
