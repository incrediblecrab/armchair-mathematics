```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

# Test the actual three-cop obstruction on witness extensions, without
# bounding the size of the ambient graph. Restrict cops to the named
# vertices, with one cop in each of three distinct cliques. The robber
# must end each turn in the vacant clique. Its type records its entire
# neighborhood on the named vertices, including its whole own clique.
start = monotonic()
deadline = start + 245
def ec(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(e)) for e in zip(p,p[1:])}
    for nr in range(3):
        q = 6-nr
        # Consecutive robber positions must be adjacent, or equal.
        # A repeated position can be represented by an adjacent true twin.
        if nr == 2 and (4,5) not in E:
            continue
        bad[nr][ec((i,j) for i,j in E if j<q)].add(tuple(sorted(
            sum(1<<i for i in range(q) if (i,j) in E) for j in range(q,6))))

E4 = list(combinations(range(4),2))
P4 = list(permutations(range(4)))
def flag(E,V):
    return sum((tuple(sorted((V[i],V[j]))) in E)<<k for k,(i,j) in enumerate(E4))
orbit = {f:min(sum(((f>>E4.index(tuple(sorted((p[i],p[j])))))&1)<<k
                   for k,(i,j) in enumerate(E4)) for p in P4) for f in range(64)}

@lru_cache(None)
def sigtable(n,I):
    rows = np.arange(1<<n)
    return sum(((rows>>v)&1)<<i for i,v in enumerate(I))

def game(sides,E,live):
    n = len(sides)
    V = range(n)
    Z = [tuple(v for v in V if sides[v]==s) for s in range(4)]
    def proj(I):
        return ec((a,b) for a,b in combinations(range(len(I)),2) if (I[a],I[b]) in E)
    if any(proj(I) in bad[0] for I in combinations(V,6)):
        return "P6",0
    if any(flag(E,I) not in live for I in product(*Z)):
        return "excluded transversal",0

    valid = np.ones(1<<n,bool)
    for I in combinations(V,5):
        d = bad[1].get(proj(I))
        if d:
            valid &= ~np.isin(sigtable(n,I),[t for t, in d])
    R = np.arange(1<<n)
    types = []
    for s in range(4):
        zm = sum(1<<v for v in Z[s])
        ok = valid & ((R&zm)==zm)
        # Any transversal containing the robber must itself be allowed.
        other = [h for h in range(4) if h!=s]
        for triple in product(*(Z[h] for h in other)):
            vs = dict(zip(other,triple))
            g = np.zeros(1<<n,dtype=np.uint8)
            for k,(a,b) in enumerate(E4):
                if a==s or b==s:
                    g |= (((R>>vs[b if a==s else a])&1)<<k).astype(np.uint8)
                elif tuple(sorted((vs[a],vs[b]))) in E:
                    g |= 1<<k
            ok &= np.isin(g,list(live))
        types.append(np.flatnonzero(ok))

    # allow[r,r'] requires every six-set of H+r+r' to avoid P6.
    # H+r and H+r' were already checked, so only four old vertices
    # remain to inspect. This permits globally inconsistent future
    # choices: a robber loss in the relaxation is therefore sound.
    allrows = np.unique(np.concatenate(types))
    rowid = {int(r):i for i,r in enumerate(allrows)}
    if not len(allrows):
        return "no safe start",0
    allow = np.ones((len(allrows),len(allrows)),bool)
    for I in combinations(V,4):
        d = bad[2].get(proj(I))
        if d:
            tab = np.ones((16,16),bool)
            for a,b in d:
                tab[a,b] = tab[b,a] = False
            sig = sigtable(n,I)[allrows]
            allow &= tab[sig[:,None],sig[None,:]]
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    replies = list(map(pack,allow))

    P = [tuple(t) for hole in range(4)
         for t in product(*(Z[s] for s in range(4) if s!=hole))]
    L = []
    for t in P:
        hole, = set(range(4))-{sides[v] for v in t}
        m = sum(1<<v for v in t)
        L.append(sum(1<<rowid[int(r)] for r in types[hole] if not int(r)&m))
    if not all(L):
        return "no safe start",0
    N = [{v}|{u for u in V if tuple(sorted((v,u))) in E} for v in V]
    moves = [[j for j,q in enumerate(P)
              if any(all(b in N[a] for a,b in zip(t,perm)) for perm in permutations(q))]
             for t in P]
    for rnd in range(1,1+sum(k.bit_count() for k in L)+1):
        pre = [sum(1<<i for i,adj in enumerate(replies) if adj & dst) for dst in L]
        nxt = L.copy()
        for i,js in enumerate(moves):
            for j in js:
                nxt[i] &= pre[j]
        if not all(nxt):
            return "three cops force capture",rnd
        if nxt==L:
            return "open",rnd
        L = nxt
    raise AssertionError("decreasing finite game failed to stabilize")

# Name an arbitrary rainbow transversal. Guards 0,1 demand a C4 on
# new vertices 4,5 (clique 2) and 6,7 (clique 3), with matching 46,57.
# A witness coinciding with a retained vertex can always be cloned:
# any cops' strategy on the clone graph projects to the original graph.
sides = (0,1,2,3,2,2,3,3)
extra = ((2,6),(2,7),(3,4),(3,5))
def extension(f,h):
    E = {e for k,e in enumerate(E4) if f>>k&1}
    E |= {(i,j) for i,j in combinations(range(8),2) if sides[i]==sides[j]}
    return E|{(4,6),(5,7)}|{e for k,e in enumerate(extra) if h>>k&1}

# Preserve the distinguished guard pair while using symmetry separately
# on the two guards, the two other classes, and the matching orientation.
def reps():
    perms = []
    for a,b,c in product(range(2),repeat=3):
        p = list(range(8))
        if a: p[0],p[1] = p[1],p[0]
        if b:
            for i,j in ((2,3),(4,6),(5,7)): p[i],p[j] = p[j],p[i]
        if c:
            for i,j in ((4,5),(6,7)): p[i],p[j] = p[j],p[i]
        perms.append(p)
    table = {}
    for f,h in product(range(64),range(16)):
        E = extension(f,h)
        key = min(ec({tuple(sorted((p[u],p[v]))) for u,v in E}) for p in perms)
        if key not in table:
            table[key] = (E,[])
        table[key][1].append((f,h))
    return list(table.values())

branches = reps()
print("colored witness extension classes:",len(branches),flush=True)
live = set(range(64))
for step in range(1,12):
    counts,rounds = Counter(),Counter()
    extendible = set()
    for E,fh in branches:
        if monotonic()>deadline:
            print("time limit; last round incomplete",flush=True)
            break
        if fh[0][0] not in live:
            continue
        status,r = game(sides,E,live)
        counts[status] += len(fh)
        if status=="open":
            extendible.update(f for f,h in fh)
        elif status=="three cops force capture":
            rounds[r] += len(fh)
    else:
        excluded = {orbit[f] for f in live-extendible}
        nxt = {f for f in live if orbit[f] not in excluded}
        print("round",step,"labeled branches:",dict(counts),
              "forced-capture rounds:",dict(rounds),"surviving transversal flags:",
              len(nxt),"unordered representatives:",sorted({orbit[f] for f in nxt}),
              "elapsed",round(monotonic()-start,1),flush=True)
        if nxt==live or not nxt:
            break
        live = nxt
        continue
    break
```
