```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment

# Couple the 66 rows formed by two antipodal swaps about one midpoint.
# They passed Turn 4 individually. The same 220 triple swaps recur across
# them. Measure precisely how often a phase must break reflection symmetry.
I = np.arange(25, dtype=np.uint8)
N = np.arange(300)
F = range(25)
A = np.array([[(x%5+y%5)%5+5*((x//5+y//5)%5) for y in F] for x in F], np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5+
               5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in F] for x in F], np.uint8)
neg = np.argmax(A==0, axis=1)
rec = np.argmax(M==1, axis=1)
u,v = np.array(list(combinations(F,2))).T
T = np.tile(I,(300,1))
T[N,u],T[N,v] = v,u
edge = np.zeros((25,25),dtype=np.int16)
edge[u,v] = edge[v,u] = N
mid = M[3,A[u,v]]
a = rec[M[A[v,neg[u]],A[v,neg[u]]]]
H = M[a[:,None],A[I,mid[:,None]]]
HI = np.argsort(H,axis=1).astype(np.uint8)
G = (H,HI)
assert len(set(map(bytes,H)))==300 and np.all(np.sum(H[:,u]>H[:,v],axis=1)%2==0)
assert np.sum(M[5,u]>M[5,v])%2==1
minmove = min(np.count_nonzero(h!=I) for h in H if np.any(h!=I))
def powers(g):
    z = [1]
    for _ in range(23):
        z.append(int(M[z[-1],g]))
    return z
gamma = next(g for g in range(2,25) if len(set(powers(g)))==24)
rays = np.array(powers(gamma)[:12])
ed = edge[A[I[:,None],rays],A[I[:,None],neg[rays]]]
assert len(set(ed.flatten().tolist()))==300

# A fixed phase c already owns singleton {c}. Its triples must avoid c
# and cannot repeat a pair. On 11 other labels the uncovered pair graph
# has even degrees; with 18 triples it would consist of just one edge.
# Hence <=17 triples per fixed phase, >=220-12*17=16 broken triples.
print("per reflection: triples, usable pairs per fixed phase, leave for 18 triples,",
      "minimum broken triples:",220,55,55-3*18,220-12*17,flush=True)

# Seek sharpness using cyclic translates of a packing on Z/12 minus {0}.
# Each chosen full orbit supplies B+j of fixed color j. Because slope
# a_j sends angular index i to i-2j modulo 12, the opposite sparse key
# has shape B-j; this preserves uniqueness on both sides.
def shift(B,j):
    return tuple(sorted((x+j)%12 for x in B))
trip = set(combinations(range(12),3))
orbs = []
while trip:
    b = min(trip)
    o = sorted({shift(b,j) for j in range(12)})
    orbs.append(o)
    trip.difference_update(o)
full = [i for i,o in enumerate(orbs) if len(o)==12]
assert len(full)==18
pairs = list(combinations(range(1,12),2))
pid = {p:j for j,p in enumerate(pairs)}
def dif(p):
    x,y = p
    return min(y-x,12+x-y)
leaves = {}
for a0,b,c,d in combinations(range(1,12),4):
    for cyc in [(a0,b,c,d),(a0,b,d,c),(a0,c,b,d)]:
        L = frozenset(tuple(sorted((cyc[j-1],cyc[j]))) for j in range(4))
        leaves.setdefault(tuple(sorted(map(dif,L))),[]).append(L)

def exact(cols, masks):
    buckets = [0]*72
    for j,m in enumerate(masks):
        x = m
        while x:
            t = x & -x
            buckets[t.bit_length()-1] |= 1<<j
            x -= t
    conflicts = []
    for m in masks:
        x = m
        f = 0
        while x:
            t = x & -x
            f |= buckets[t.bit_length()-1]
            x -= t
        conflicts.append(f)
    def dfs(C,R):
        if not C:
            return []
        best = len(masks)+1
        x = C
        while x:
            t = x & -x
            opts = R & buckets[t.bit_length()-1]
            n = opts.bit_count()
            if not n:
                return None
            if n<best:
                best,choices = n,opts
            x -= t
        while choices:
            t = choices & -choices
            j = t.bit_length()-1
            r = dfs(C ^ masks[j],R & ~conflicts[j])
            if r is not None:
                return [j]+r
            choices -= t
        return None
    return dfs(cols,(1<<len(masks))-1)

base = {}
tries = 0
for omit in full:
    inc = [i for i in full if i!=omit]
    # The short orbit contributes one distance-4 pair per translate
    # on average. The omitted full orbit supplies the other three.
    sig = tuple(sorted([4]+[dif(p) for p in combinations(orbs[omit][0],2)]))
    for L in leaves.get(sig,[]):
        tries += 1
        opts, masks = [],[]
        for j,i in enumerate(inc):
            for B in orbs[i]:
                pp = list(combinations(B,2))
                if 0 not in B and not L.intersection(pp):
                    opts.append((i,B))
                    masks.append((1<<j)|sum(1<<(17+pid[p]) for p in pp))
        cols = ((1<<72)-1)^sum(1<<(17+pid[p]) for p in L)
        sol = exact(cols,masks)
        if sol is not None:
            base = dict(opts[j] for j in sol)
            break
    if base:
        break
if not base:
    # Still certify a partial coloring if cyclic sharpness failed.
    used = set()
    for i in full:
        for B in orbs[i]:
            pp = set(combinations(B,2))
            if 0 not in B and not pp.intersection(used):
                base[i] = B
                used.update(pp)
                break
print("primitive field label / exact-cover leaves tried / fixed-color base triples:",
      gamma,tries,sorted(base.values()),flush=True)
missing = [i for i in range(len(orbs)) if i not in base]
print("anomaly orbit representatives:",[orbs[i][0] for i in missing],flush=True)

def opp(pi,ks,s):
    return np.take_along_axis(G[s][ks],pi[G[1-s][ks]],axis=1)

D = [{bytes(t):k for k,t in enumerate(T)},{}]
for k,t in enumerate(T):
    D[1][bytes(opp(t,[k],0)[0])] = k
assert len(D[1])==300
broken = Counter()
for i,o in enumerate(orbs):
    B = base.get(i,o[0])
    offset = 0 if i in base else 1+missing.index(i)
    for j in range(len(o)):
        x,y,z = shift(B,j)
        for c in F:
            p = T[ed[c,z]][T[ed[c,y]][T[ed[c,x]]]]
            k = int(ed[A[c,offset],j])
            b = bytes(p)
            r = bytes(opp(p,[k],0)[0])
            assert b not in D[0] and r not in D[1]
            D[0][b] = D[1][r] = k
            broken[c] += int(mid[k]!=c)
assert set(D[0])==set(D[1]) and len(D[0])==5800
core = set(D[0])
rows = [[T[ed[c,y]][T[ed[c,x]]] for x,y in combinations(range(12),2)] for c in F]
anomalies = [Counter(),Counter()]
for c in F:
    for w in rows[c]:
        PP = w[T[ed[c]]]
        for s in (0,1):
            ks = np.array([D[s][bytes(p)] for p in PP])
            assert len(set(ks.tolist()))==12
            centers = mid[ks] if s==0 else M[2,M[a[ks],mid[ks]]]
            anomalies[s][int(np.sum(centers!=c))] += 1
print("core full left/right keys; broken triples per midpoint:",len(core),sorted(Counter(broken.values()).items()))
print("nonfixed slots among the 12 fixed row slots, all 1650 rows, each orientation:",
      [sorted(z.items()) for z in anomalies],flush=True)

# Fill all 300 slots of the same 66 rows about midpoint zero in BOTH
# orientations, preserving every core assignment at all 25 midpoints.
rng = np.random.Generator(np.random.PCG64(250306))
BAD = 1<<43
cuts = [0,0]
def extend(w,s):
    P = w[T]
    old = np.array([D[s].get(bytes(p),-1) for p in P])
    fixed = old[old>=0]
    assert len(set(fixed))==len(fixed)
    ix = np.flatnonzero(old<0)
    ks = np.setdiff1d(N,fixed)
    if not len(ix):
        return True
    prior = np.frombuffer(b''.join(D[s]),dtype=np.uint8).reshape(-1,25)
    pk = np.fromiter(D[s].values(),dtype=np.int16)
    d = np.count_nonzero(prior!=w,axis=1)
    near = np.flatnonzero((d<=6)&np.isin(pk,ks))
    ok = np.ones((300,300),bool)
    for off in range(0,len(near),512):
        sl = near[off:off+512]
        q = prior[sl]
        after = (d[sl,None].astype(np.int8)+(q[:,u]!=w[v])+(q[:,v]!=w[u])
                 -(q[:,u]!=w[u])-(q[:,v]!=w[v]))
        j,t = np.nonzero(after<=4)
        ok[t,pk[sl[j]]] = False
    ok = ok[np.ix_(ix,ks)]
    keys = []
    for i,pi in enumerate(np.argsort(P[ix],axis=1).astype(np.uint8)):
        rr = list(map(bytes,opp(pi,ks,s)))
        keys.append(rr)
        ok[i] &= np.fromiter((r not in D[1-s] for r in rr),bool,count=len(rr))
    cost = rng.integers(0,1<<24,ok.shape,dtype=np.int64)
    cost[~ok] = BAD
    for _ in range(300):
        ii,jj = linear_sum_assignment(cost)
        if np.any(cost[ii,jj]==BAD):
            return False
        used = set()
        dup = []
        for i,j in zip(ii,jj):
            b = keys[i][j]
            if b in used:
                dup.append((i,j))
            used.add(b)
        if not dup:
            for i,j in zip(ii,jj):
                b,r,k = bytes(P[ix[i]]),keys[i][j],int(ks[j])
                D[s][b] = D[1-s][r] = k
            return True
        for i,j in dup:
            cost[i,j] = BAD
        cuts[s] += len(dup)
    return False

done = [[I],[I]]
stalled = False
for j,w in enumerate(rows[0]):
    for s in (j%2,1-j%2):
        if not extend(w,s):
            print("greedy stall (not UNSAT):",j,s,flush=True)
            stalled = True
            break
        done[s].append(w)
    if stalled:
        break
groups = [[] for _ in N]
for b,k in D[0].items():
    groups[k].append(b)
right = {}
total = maxsupp = 0
for k,raw in enumerate(groups):
    ps = np.frombuffer(b''.join(raw),dtype=np.uint8).reshape(-1,25)
    for p in H[k][np.argsort(ps,axis=1)[:,HI[k]]]:
        assert bytes(p) not in right
        right[bytes(p)] = k
    zz = ps[:,T].reshape(-1,25)
    ss = set(map(bytes,zz))
    assert len(ss)==len(raw)*300
    total += len(ss)
    maxsupp = max(maxsupp,int(np.count_nonzero(zz!=I,axis=1).max()))
    assert all(bytes(w) in ss for w in done[0])
    assert all(bytes(HI[k][w[H[k]]]) in ss for w in done[1])  # these w are involutions
assert right==D[1] and 2*maxsupp<minmove
print("certified centers / distinct T-products / complete rows by orientation / matching cuts:",
      len(D[0]),total,[len(x) for x in done],cuts)
print("max sparse product support / minimum nonidentity affine support / phase SHA256:",
      maxsupp,minmove,sha256(b''.join(b+D[0][b].to_bytes(2,'little')
                                     for b in sorted(D[0]))).hexdigest())
```
