```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def host(d, seed):
    rng = Random(seed)
    F = [tuple(range(9)), tuple(reversed(range(9)))]
    for h in range(1,d):
        n = 7*h+2
        occ = [[] for _ in range(n)]
        for f,P in enumerate(F):
            for i,v in enumerate(P):
                occ[v].append((f,i))
        ys = [v for v in range(n) if len(occ[v]) == 2]
        if seed%4 == 0 and h > 1:
            ys = [v for v in ys if v >= n-6]
        elif seed%4 == 1:
            def fresh(v):
                f,i = occ[v][0]
                return sum(len(occ[F[f][(i+j)%9]]) == 2 for j in (-1,1))
            top = max(map(fresh,ys))
            ys = [v for v in ys if fresh(v) == top]
        y = rng.choice(ys)
        f,i = rng.choice(occ[y])
        P = F[f]
        path = (y,)+tuple(range(n+1,n+7))+(n,)
        F[f] = P[:i]+(n,)+P[i+1:]
        F.extend([(P[i-1],)+path,(P[(i+1)%9],)+path[::-1]])
    return F

def incidence(F,d):
    adj = [0]*(7*d+2)
    D = [0]*len(F)
    half = {}
    cav = []
    for f,P in enumerate(F):
        for i,u in enumerate(P):
            v = P[(i+1)%9]
            adj[u] |= 1<<v
            if (v,u) not in half:
                half[u,v] = f,i
                continue
            g,j = half.pop((v,u))
            D[g] |= 1<<f
            D[f] |= 1<<g
            Q = F[g]
            p = P[i+1:]+P[:i+1]
            q = Q[j+1:]+Q[:j+1]
            R = p+q[1:-1]
            if len(set(R)) == 16:
                sides = tuple(sum(1<<w for w in R[t::2]) for t in (0,1))
                cav.append((f,g,u,v,R,sides))
    assert not half
    return adj,D,cav

def oracle(adj):
    @lru_cache(None)
    def a(s):
        if not s:
            return 0
        high = -1
        for u in bits(s):
            k = (adj[u]&s).bit_count()
            if k < 2:
                return 1+a(s & ~((1<<u)|adj[u]))
            if k > high:
                high,piv = k,u
        comp = front = s & -s
        while front:
            t = 0
            for u in bits(front):
                t |= adj[u]
            front = t & s & ~comp
            comp |= front
        if comp != s:
            return a(comp)+a(s^comp)
        if high == 2:
            return s.bit_count()//2
        t = s ^ (1<<piv)
        return max(a(t),1+a(t & ~adj[piv]))
    return a

def matching_oracle(D):
    @lru_cache(None)
    def pm(s):
        if not s:
            return True
        u = min(bits(s),key=lambda v:(D[v]&s).bit_count())
        t = s ^ (1<<u)
        return any(pm(t ^ (1<<v)) for v in bits(D[u]&t))
    return pm

def walk6(H,u):
    s = 1<<u
    for _ in range(6):
        t = 0
        for v in bits(s):
            t |= H[v]
        s = t
    return s

def flip(F,adj,cav,rng,target,cap,previous):
    order = [(c,j) for c in cav for j in range(1,8)]
    rng.shuffle(order)
    full = (1<<len(adj))-1
    for (f,g,u,v,R,_),j in order:
        x,y = R[j],R[j+8]
        if tuple(sorted((u,v))) == previous or adj[x] & (1<<y):
            continue
        H = adj.copy()
        H[u] ^= 1<<v
        H[v] ^= 1<<u
        if walk6(H,x) & (1<<y):
            continue
        if cap is not None:
            H[x] |= 1<<y
            H[y] |= 1<<x
            a = oracle(H)
            A = a(full)
            a.cache_clear()
            if A > target+cap:
                continue
        S = R[j:]+R[:j]
        F[f],F[g] = S[:9],S[8:]+S[:1]
        return (u,v,x,y)
    return None

def exact_relax(adj,a,full,p,q):
    # A true independent set can violate precisely a subset of the two
    # deleted original edges. Force the endpoints of that subset, then
    # use the original-graph oracle on the remaining vertices.
    edges = [p[2:4],q[2:4]]
    H = adj.copy()
    for u,v in edges:
        H[u] ^= 1<<v
        H[v] ^= 1<<u
    cases = []
    for m in range(4):
        inc = 0
        for j in bits(m):
            u,v = edges[j]
            inc |= (1<<u)|(1<<v)
        if any(H[u]&inc for u in bits(inc)):
            continue
        exc = inc
        for u in bits(inc):
            exc |= adj[u]
        cases.append((inc,exc,inc.bit_count()))
    out = []
    for s in p[5]:
        for t in q[5]:
            forbid = s|t
            out.append(max(w+a(full & ~(exc|forbid)) for inc,exc,w in cases
                           if not inc&forbid))
    return tuple(out)

def probe(d,seed,steps,F,adj,D,cav,row):
    base = 3*d+1
    full = (1<<len(adj))-1
    faces = (1<<len(F))-1
    a = oracle(adj)
    pm = matching_oracle(D)
    assert pm(faces)
    delta = a(full)-base
    assert delta >= 0
    row["snapshots"] += 1
    row["host_delta_"+str(delta)] += 1
    branch = sum(s.bit_count() >= 3 for s in adj)
    for p,q in combinations(cav,2):
        f,g,u,v = p[:4]
        i,j,x,y = q[:4]
        if len({f,g,i,j}) != 4:
            continue
        row["pairs"] += 1
        deleted = (u,v,x,y)
        lost = sum(adj[z].bit_count() >= 3 > adj[z].bit_count()-deleted.count(z)
                   for z in set(deleted))
        if branch-lost <= 14:
            row["conservative_core_skip"] += 1
            continue
        if pm(faces ^ ((1<<f)|(1<<g)|(1<<i)|(1<<j))):
            # Match the remaining odd faces. Delete one primal edge per
            # matched pair. Every resulting face is even and BOTH rims
            # stay intact. All chords across rim parities still respect
            # this bipartition, including in the complete K8,8 relaxation.
            # Removing one endpoint of each marked edge costs <= d-2.
            row["dual_matching_block"] += 1
            continue
        vals = exact_relax(adj,a,full,p,q)
        gap = max(vals)-base
        row["nonextendable_relax_delta_"+str(gap)] += 1
        if gap < 0:
            print("TRACE LEAD (not a counterexample):",d,seed,steps,(u,v),(x,y),
                  "four exact maxima",vals,"oriented faces",F,flush=True)
            a.cache_clear()
            pm.cache_clear()
            return True
    a.cache_clear()
    pm.cache_clear()
    return False

# A diameter exchange by itself never wins: its 9d edges admit an
# odd-cycle edge cover of size <= 9d/9 by Lemma 1. Removing one endpoint
# per cover edge leaves >= 6d+2 bipartite vertices. Instead try TWO
# opposite-parity cavity fillings on hosts changed by repeated exchanges.
deadline = monotonic()+220
stats = {d:Counter() for d in range(5,11)}
stop = False
for seed in range(1000):
    for d,row in stats.items():
        rng = Random(197999*d+9176*seed)
        F = host(d,seed)
        steps = []
        last = None
        for it in range(1,32):
            if monotonic() >= deadline:
                stop = True
                break
            adj,D,cav = incidence(F,d)
            cap = (None,0,1,1)[seed%4]
            mv = flip(F,adj,cav,rng,3*d+1,cap,last)
            if mv is None:
                row["stalled"] += 1
                break
            steps.append(mv)
            last = tuple(sorted(mv[2:]))
            row["exchanges"] += 1
            if it in (1,3,7,15,31):
                adj,D,cav = incidence(F,d)
                if probe(d,seed,steps,F,adj,D,cav,row):
                    stop = True
                    break
        if stop:
            break
    if stop:
        break
for d,row in stats.items():
    print(d,dict(sorted(row.items())))
```
