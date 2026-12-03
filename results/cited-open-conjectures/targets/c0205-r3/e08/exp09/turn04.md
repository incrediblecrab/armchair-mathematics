```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import gzip, json, os, pickle, tempfile
import numpy as np

class ForestReader(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError("expected only tuples, lists and integers")

with open("/tmp/trigadget-forests-xbeksayc.pickle", "rb") as f:
    forests = ForestReader(f).load()
assert len(forests) == 102

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def mask(I):
    return sum(1 << i for i in I)

def local(n):
    N = (1 << n) - 1
    U, W, S = [], [], []
    for z in range(3):
        for I in combinations(range(n), z):
            s = mask(I)
            w = N ^ s
            while True:
                U.append(N ^ s ^ w); W.append(w); S.append(z)
                if not w: break
                w = (w-1) & (N ^ s)
    U, W, S = map(lambda t: np.array(t, dtype=np.int32), (U, W, S))
    pop = np.array([i.bit_count() for i in range(N+1)], dtype=np.int16)
    cap = np.empty((N+1, len(U)), dtype=np.int8)
    for X in range(N+1):
        xu = pop[U & X]
        upper = np.zeros(len(U), dtype=np.int16)
        unmet = upper.copy()
        for j in range(n):
            num = X.bit_count() - ((X >> j) & 1) - ((W >> j) & 1)*xu
            upper += np.minimum(3, num).astype(np.int16)
            unmet += np.maximum(0, 2-num).astype(np.int16)
        cap[X] = np.minimum(upper, 3*n-3-unmet)
    return U, W, S, cap

loc = {n: local(n) for n in (7,8)}
ia, ib = [], []
for z in range(3):
    i = np.flatnonzero(loc[7][2] == z)
    j = np.flatnonzero(loc[8][2] == 2-z)
    ia.append(np.repeat(i, len(j))); ib.append(np.tile(j, len(i)))
ia, ib = np.concatenate(ia), np.concatenate(ib)
gu = loc[7][1][ia] | (loc[8][0][ib] << 7)
gw = loc[7][0][ia] | (loc[8][1][ib] << 7)
pop = np.array([i.bit_count() for i in range(32768)], dtype=np.int8)
good = (pop[gu] >= 2) & (pop[gw] >= 2)
ia, ib, gu, gw = (x[good] for x in (ia,ib,gu,gw))
ub = [pack((gu >> x) & 1) for x in range(15)]
wb = [pack((gw >> x) & 1) for x in range(15)]
ucap = [pack(pop[gu] >= i) for i in range(16)]
wcap = [pack(pop[gw] >= i) for i in range(16)]
allcuts = (1 << len(gu))-1

def skeletons(n):
    high = (5,6) if n == 7 else (7,)
    low = tuple(i for i in range(n) if i not in high)
    for ends in permutations(low, len(high)):
        rem = tuple(v for v in low if v not in ends)
        for t in combinations(rem,3):
            if n == 8 and t[0] != rem[0]: continue
            r = tuple(v for v in rem if v not in t)
            for x in t:
                for y in r or (None,):
                    yield (tuple(zip(high, ends)) + tuple((x,j) for j in t if j != x)
                           + tuple((y,j) for j in r if j != y))

sn, permits = {}, {}
for n in (7,8):
    u,w = loc[n][:2]
    sn[n] = []
    compat = []
    for T in skeletons(n):
        nb = [0]*n
        ok = np.ones(len(u), dtype=bool)
        for x,y in T:
            nb[x] |= 1 << y; nb[y] |= 1 << x
            ok &= ((((u >> x) & (w >> y)) | ((u >> y) & (w >> x))) & 1) == 0
        sn[n].append(tuple(nb))
        compat.append(ok)
    permits[n] = [pack(row) for row in np.array(compat).T]
assert (len(sn[7]),len(sn[8])) == (60,630)

@lru_cache(None)
def initial(n, ell):
    active = mask(j for j,nb in enumerate(sn[n])
                  if all(a.bit_count() <= b for a,b in zip(nb,ell)))
    sums = [0]
    for v in ell: sums += [i+v for i in sums]
    possible = (np.array(sums,dtype=np.int8)[:,None] <= loc[n][3]).all(axis=0)
    possible &= np.array([bool(t & active) for t in permits[n]])
    return active, pack(possible[ia if n == 7 else ib])

def branch(adj, x, y):
    seen = {y,x}; Q = [x]
    for u in Q:
        for v in adj[u]:
            if v not in seen:
                seen.add(v); Q.append(v)
    return Q

def domains(adj,delta,lower):
    ell = tuple(3+d-len(a) for d,a in zip(delta,adj))
    a,da = initial(7,ell[:7]); b,db = initial(8,ell[7:])
    H = [(x,y) for x in range(7,15) for y in adj[x]]
    cross = [ub[x] & wb[y] for x,y in H]
    pre = [da & db]
    for t in cross: pre.append(pre[-1] & ~t)
    post = allcuts; D = [None]*len(H)
    for j in reversed(range(len(H))):
        x,y = H[j]
        l = 1+sum(delta[v]+lower[v] for v in branch(adj,x,y))
        r = 1+sum(delta[v]+lower[v] for v in branch(adj,y,x))
        t = pre[j] & post & cross[j] & ucap[l] & wcap[r]
        post &= ~cross[j]
        raw = np.frombuffer(t.to_bytes((len(gu)+7)//8,"little"),dtype=np.uint8)
        ix = np.flatnonzero(np.unpackbits(raw,bitorder="little"))
        D[j] = list(zip(gu[ix].tolist(),gw[ix].tolist(),ia[ix].tolist(),ib[ix].tolist()))
    assert all(D)
    return ell,H,D,[a,b]

# Bit t of a DP integer represents the used vertex set t. Adding a group
# option m is permitted precisely when t&m==0; the new index is then t+m.
N = 1 << 15
without = [pack(((np.arange(N) >> x) & 1) == 0) for x in range(15)]
@lru_cache(maxsize=8192)
def disjoint(m):
    if not m: return (1 << N)-1
    b = m & -m
    return without[b.bit_length()-1] & disjoint(m-b)

def supported(groups):
    out = []
    for j,g in enumerate(groups):
        reachable = 1
        for other in sorted(groups[:j]+groups[j+1:], key=len):
            nxt = 0
            for m in other: nxt |= (reachable & disjoint(m)) << m
            reachable = nxt
            if not reachable: break
        out.append({m for m in g if reachable & disjoint(m)})
    return out

@lru_cache(maxsize=2048)
def reserves(n,i,d,active):
    # All possible full light-neighbor sets at the high copy of vertex i.
    # Record which skeletons each such choice can still realize at i.
    pool = {}
    for js in combinations([j for j in range(n) if j != i],d):
        m = mask(js)
        s = mask(k for k,nb in enumerate(sn[n]) if nb[i] & ~m == 0) & active
        if s: pool[m << (0 if n == 7 else 7)] = s
    return pool

def prune(ell,H,D,active):
    incident = [[j for j,e in enumerate(H) if x in e] for x in range(15)]
    rounds = 0
    while True:
        before = (sum(map(len,D)),tuple(active))
        rounds += 1
        for side,n in enumerate((7,8)):
            f = 2+side
            for dom in D:
                union = 0
                for p in {row[f] for row in dom}: union |= permits[n][p]
                active[side] &= union
            if not active[side]: return "no shared class skeleton",rounds
            for j,dom in enumerate(D):
                D[j] = [row for row in dom if permits[n][row[f]] & active[side]]
                if not D[j]: return "incompatible class skeletons",rounds

        for x,edges in enumerate(incident):
            side = int(x >= 7); n = 7+side; i = x-7*side
            # At a common head (A) the tail shores are disjoint; at a
            # common tail (B) the head shores are disjoint. Every one
            # must also avoid the SAME full set of light neighbors of x.
            pool = reserves(n,i,ell[x],active[side])
            groups = [{row[side] for row in D[j]} for j in edges] + [set(pool)]
            ok = supported(groups)
            if not ok[-1]: return "no simultaneous star and light neighbors",rounds
            a = 0
            for m in ok[-1]: a |= pool[m]
            active[side] &= a
            for j,valid in zip(edges,ok):
                D[j] = [row for row in D[j] if row[side] in valid]
                assert D[j]
        if (sum(map(len,D)),tuple(active)) == before: return "survives",rounds

stats = Counter(); rounds = Counter(); sizes = Counter()
fd,path = tempfile.mkstemp(prefix="trigadget-simultaneous-",suffix=".jsonl.gz")
os.close(fd)
with gzip.open(path,"wt",encoding="ascii") as f:
    for adj,delta,lower in forests:
        ell,H,D,active = domains(adj,delta,lower)
        reason,k = prune(ell,H,D,active)
        stats[reason] += 1; rounds[reason,k] += 1
        if reason == "survives":
            sizes[min(map(len,D))] += 1
            f.write(json.dumps([adj,delta,lower,H,active,
                                [[row[:2] for row in dom] for dom in D]],
                               separators=(",",":"))+"\n")
print("q=3,h=12; input forest orbits",len(forests),"outcomes",dict(stats))
print("rounds",dict(sorted(rounds.items())),"surviving minimum cut-domain sizes",dict(sorted(sizes.items())))
if stats["survives"]: print("surviving forests and pruned global witness domains",path)
else: os.remove(path)
```
