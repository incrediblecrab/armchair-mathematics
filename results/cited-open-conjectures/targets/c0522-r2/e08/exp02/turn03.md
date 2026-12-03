```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx

n = (1, 3, 5, 5, 7, 7)
st = (0, 1, 4, 9, 14, 21)
cm = [((1 << m) - 1) << a for a, m in zip(st, n)]
cell = [i for i in range(6) for _ in range(n[i])]
pairs = list(combinations(range(6), 2))
pid = {p: i for i, p in enumerate(pairs)}
X = pid[2, 3]
ALL = (1 << 28) - 1
LOW = (1 << 14) - 1

def et(u, v):
    i, j = sorted((cell[u], cell[v]))
    if i == j:
        return 14 + i
    if (i, j) == (2, 3) and abs(u-v) == 5:
        return 20
    return pid[i, j]

T = [[et(u,v) if v != u else -1 for v in range(28)] for u in range(28)]
weights = Counter(T[u][v] for u,v in combinations(range(28),2))
def on(z,t):
    return 1-((z >> X) & 1) if t == 20 else (z >> t) & 1

def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def adj(z):
    return [sum(1 << v for v,t in enumerate(row) if t >= 0 and on(z,t))
            for row in T]

def parts(m,g):
    out = []
    while m:
        c = f = m & -m
        while f:
            a = 0
            for u in vertices(f):
                a |= g[u]
            f = a & m & ~c
            c |= f
        out.append(c)
        m ^= c
    return out

Z = np.arange(1 << 20, dtype=np.int32)
lo = np.full(len(Z),28,np.int32)
hi = np.zeros_like(lo)
for u in st:
    d = sum(k*on(Z,t) for t,k in Counter(T[u]).items() if t >= 0)
    lo, hi = np.minimum(lo,d), np.maximum(hi,d)
Z = Z[(lo >= 16) & (lo != hi)]
canon = Z.copy()
for i,j in [(0,1),(1,0),(1,1)]:
    perm = [0,1,2+i,3-i,4+j,5-j]
    Y = np.zeros_like(Z)
    for (a,b),t in pid.items():
        Y |= ((Z >> t) & 1) << pid[tuple(sorted((perm[a],perm[b])))]
    for a in range(1,6):
        Y |= ((Z >> (14+a)) & 1) << (14+perm[a])
    canon = np.minimum(canon,Y)
multiplicity = Counter(map(int,canon))
raw_count = len(Z)
del Z, lo, hi, canon, Y

@lru_cache(None)
def lowgood(z):
    g = adj(z)
    @lru_cache(None)
    def good(m):
        if not m:
            return True
        b = m & -m
        return any(good(m ^ b ^ (1 << v)) for v in vertices(m & g[b.bit_length()-1]))
    return good(LOW)

smallbits = sum(1 << t for (a,b),t in pid.items() if b < 4) + sum(1 << (14+i) for i in (1,2,3))
groups = [[],[],[]]  # both bad, both good, mismatch
for z in sorted(multiplicity):
    a,b = lowgood(z & smallbits), bool(on(z,pid[4,5]))
    groups[int(a) if a == b else 2].append(z)
print("eligible labeled, swap-canonical, priority groups [bad,good,mismatch]:",
      raw_count,len(multiplicity),list(map(len,groups)),flush=True)

def signature(m):
    L, R = (m >> 4) & 31, (m >> 9) & 31
    return tuple((m & cm[i]).bit_count() for i in (0,1,4,5)) + (
        (L & ~R).bit_count(), (R & ~L).bit_count(), (L & R).bit_count())

def rep(sig):
    a,b,e,f,l,r,h = sig
    m = sum(((1 << k)-1) << st[i] for k,i in zip((a,b,e,f),(0,1,4,5)))
    L = (1 << (l+h))-1
    R = ((1 << h)-1) | (((1 << r)-1) << (h+l))
    return m | (L << 4) | (R << 9)

states = []
for ordinary in product(range(2),range(4),range(8),range(8)):
    for l in range(6):
        for r in range(6-l):
            for h in range(6-l-r):
                k = sum(ordinary)+l+r+2*h
                if k <= 14 and k % 2 == 0:
                    states.append((k,ordinary+(l,r,h)))
states.sort()
masks = [rep(sig) for k,sig in states]
idx = {sig:i for i,(k,sig) in enumerate(states)}
def ix(m): return idx[signature(m)]
half = np.array([i for i,(k,_) in enumerate(states) if k == 14],np.int32)
opp = np.array([ix(ALL ^ masks[i]) for i in half],np.int32)
assert all(ix(m) == i for i,m in enumerate(masks))
assert np.array_equal(opp[opp-half[0]],half)

layers = []
force = defaultdict(list)
for k in range(2,15,2):
    rows = [i for i,(a,_) in enumerate(states) if k == a]
    ch, ty = [],[]
    for i in rows:
        m = masks[i]
        vv = list(vertices(m))
        u = vv[0]
        ch.append([ix(m ^ (1 << u) ^ (1 << v)) for v in vv[1:]])
        ty.append([T[u][v] for v in vv[1:]])
        if k == 14:
            for t,c in {(T[u][v],ix(m ^ (1 << u) ^ (1 << v)))
                        for u,v in combinations(vv,2)}:
                force[t].append((i,c))
    layers.append((slice(rows[0],rows[-1]+1),np.array(ch,np.int32).T,np.array(ty,np.int32).T))
F = {t:np.array(rc,np.int32).T for t,rc in force.items()}
print("even DP states <=14; half signatures:", len(states),len(half),flush=True)

records = {}
for group in groups[:2]:
    for offset in range(0,len(group),128):
        zz = np.array(group[offset:offset+128],np.int32)
        active = np.array([on(zz,t) for t in range(21)],np.int32)
        p = np.zeros((len(states),len(zz)),np.int32)
        p[0] = 1
        for sl,children,types in layers:
            for c,t in zip(children,types):
                p[sl] += p[c]*active[t]
        good = p[half] > 0
        assert np.all(np.any(good,axis=0))
        keep = np.flatnonzero(np.all(good == (p[opp] > 0),axis=0))
        if not len(keep):
            continue
        q = np.ascontiguousarray(p[:,keep])
        flags = np.zeros(len(keep),np.int32)
        for t,(r,c) in F.items():
            eq = np.any((q[r] > 0) & (q[r] == q[c]),axis=0)
            flags |= (eq * active[t,keep]) << t
        for b,fl in zip(keep,flags):
            z,fl = int(zz[b]),int(fl)
            bad = [masks[i] for i in half[~good[:,b]]]
            E = sum(w for t,w in weights.items() if on(z,t))
            I = sum(w for t,w in weights.items() if (fl >> t) & 1)
            records[z] = bad,fl,I,E
    rr = [records[z] for z in group if z in records]
    print("group tested/extending/with bad halves:",len(group),len(rr),sum(bool(b) for b,_,_,_ in rr))
    print("forced type counts histogram:",sorted(Counter(fl.bit_count() for _,fl,_,_ in rr).items()))
    print("types ever individually indispensable:",
          sorted({t for _,fl,_,_ in rr for t in range(21) if fl & (1 << t)}),flush=True)

print("paired-bad representatives: z, bad signatures, other than whole, connected, I, E")
for z,(b,fl,I,E) in records.items():
    if b:
        print(z,len(b),sum(m not in (LOW,ALL ^ LOW) for m in b),
              sum(len(parts(m,adj(z))) == 1 for m in b),I,E)
print("extending labeled; largest I; smallest E-I; minimal:",
      sum(multiplicity[z] for z in records),max(x[2] for x in records.values()),
      min(x[3]-x[2] for x in records.values()),sum(I == E for _,_,I,E in records.values()),flush=True)

# Independent literal-vertex audit of the highest indispensable-edge fraction.
best = max(records,key=lambda z: records[z][2]/records[z][3])
g = adj(best)
@lru_cache(maxsize=220000)
def pm(m):
    if not m: return 1
    b = m & -m
    return sum(pm(m ^ b ^ (1 << v)) for v in vertices(g[b.bit_length()-1] & m))

floor, witness, bad = {},{},[]
for i in half:
    m = masks[i]
    p,q = pm(m),pm(ALL ^ m)
    assert bool(p) == bool(q)
    if not p:
        bad.append(m)
        continue
    for u,v in combinations(vertices(m),2):
        t = T[u][v]
        if on(best,t) and floor.get(t) != 0:
            left = p-pm(m ^ (1 << u) ^ (1 << v))
            if left < floor.get(t,10**9):
                floor[t] = left
                witness[t] = (u,v,tuple(vertices(m)),p,q)
assert bad == records[best][0]
assert sum(1 << t for t in floor if floor[t] == 0) == records[best][1]
print("best z, degrees, cliques, complete joins, exception:",
      best,[g[i].bit_count() for i in st],[i for i in range(1,6) if on(best,14+i)],
      [p for p,t in pid.items() if t != X and on(best,t)],"crown" if on(best,X) else "matching")
print("best bad halves:",[list(vertices(m)) for m in bad])
print("minimum matchings surviving single-edge deletion on good halves by type:",sorted(floor.items()))
print("forced witnesses (type,u,v,half,P(half),P(complement)):",
      [(t,*witness[t]) for t in sorted(floor) if floor[t] == 0],flush=True)

# Uncolored isomorphism, including isomorphisms not preserving the six cells.
def quotient(z):
    g = adj(z)
    unseen = set(range(28))
    classes = []
    while unseen:
        u = min(unseen)
        C = sorted(v for v in unseen if not ((g[u]^g[v]) & ~((1 << u)|(1 << v))))
        classes.append(C)
        unseen.difference_update(C)
    H = nx.Graph()
    for a,C in enumerate(classes):
        u = C[0]
        tri = sum((g[u] & g[v]).bit_count() for v in vertices(g[u]))//2
        lab = (len(C),int(len(C)>1 and bool(g[u] & (1 << C[-1]))),g[u].bit_count(),tri)
        H.add_node(a,label=lab)
    for a,b in combinations(range(len(classes)),2):
        if g[classes[a][0]] & (1 << classes[b][0]):
            H.add_edge(a,b)
    labs = [H.nodes[a]["label"] for a in H]
    key = tuple(sorted((labs[a],tuple(sorted(labs[b] for b in H[a]))) for a in H))
    return key,H

buckets = defaultdict(list)
classes = {}
for z in sorted(multiplicity):
    key,H = quotient(z)
    for u,J in buckets[key]:
        if nx.is_isomorphic(H,J,node_match=lambda a,b:a["label"] == b["label"]):
            classes[u].append(z)
            break
    else:
        buckets[key].append((z,H))
        classes[z] = [z]
assert all(len({z in records for z in C}) == 1 for C in classes.values())
print("uncolored isomorphism classes: all, extendable, extendable with bad halves:",
      len(classes),sum(u in records for u in classes),
      sum(u in records and bool(records[u][0]) for u in classes),flush=True)
```
