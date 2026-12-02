```python
from functools import cache
from itertools import combinations
from math import comb
from random import Random
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()
ch = [(a,b) for a in range(13) for b in range(a+2,13) if (a,b)!=(0,12)]
bit = {e:1<<j for j,e in enumerate(ch)}
def bits(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x ^= z
@cache
def tri(a,b):
    if b-a<=2:
        return (0,)
    return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,12))
ea,eb = bit[0,2],bit[1,3]
rot = [bit[tuple(sorted(((a+1)%13,(b+1)%13)))] for a,b in ch]
A = [t for t in T if t&ea]
rng = Random(613)
rng.shuffle(A)
B = [sum(rot[j] for j in bits(t)) for t in A]
O = [t for t in T if not t&(ea|eb)]
m = len(A)
U = (1<<m)-1
assert len(ch)==65 and len(O)==25194 and m==16796
assert set(B)=={t for t in T if t&eb} and all(not a&b for a,b in zip(A,B))
def cols(V):
    c = [0]*65
    for i,t in enumerate(V):
        v = 1<<i
        for j in bits(t):
            c[j] |= v
    return c
def disj(t,c):
    h = 0
    for j in bits(t):
        h |= c[j]
    return U^h
ca,cb,co = cols(A),cols(B),cols(O)
oa = [disj(t,ca) for t in O]
ob = [disj(t,cb) for t in O]

# If h is selected, its two surviving stars initially occupy at most
# m-empty rotation classes. Merge disjoint surviving A-only and B-only
# classes using cyclic offsets in the shuffled index order. Each merge
# is a further unit of certified loss, regardless of the other outsiders.
offsets = rng.sample(range(1,m),128)
match = []
for k in offsets:
    c = bytearray((m+7)//8)
    for i,a in enumerate(A):
        if not a&B[(i+k)%m]:
            c[i>>3] |= 1<<(i%8)
    match.append((k,int.from_bytes(c,'little')))
def shr(x,k):
    return (x>>k)|((x&((1<<k)-1))<<(m-k))
def shl(x,k):
    return ((x<<k)&U)|(x>>(m-k))
def loss(a,b):
    empty = (a&b).bit_count()
    l,r = b&~a,a&~b
    initial = l.bit_count()
    for k,c in match:
        z = l&c&shr(r,k)
        if z:
            l ^= z
            r ^= shl(z,k)
    return empty+initial-l.bit_count()
losses = np.array([loss(a,b) for a,b in zip(oa,ob)],dtype=np.int32)
assert all(d<=min(a.bit_count(),b.bit_count()) for d,a,b in zip(losses,oa,ob))
print("one-outsider certified star losses: min/median/max",
      int(losses.min()),int(np.median(losses)),int(losses.max()),"sec",round(monotonic()-start,1),flush=True)

# Combinadic tables of exact numbers of outsiders extending 3,4,5 chords.
C = np.array([[comb(i,j) for i in range(66)] for j in range(6)],dtype=np.int32)
tt = np.array([list(bits(t)) for t in O],dtype=np.int32).T
W = {j:np.zeros(comb(65,j),dtype=np.int32) for j in (3,4,5)}
levels = np.array(list(range(128,8193,128))+[9216,10240,12288,14336,16796,25195])
binid = np.searchsorted(levels,losses,side='right')
Wlow = np.zeros((len(levels),comb(65,3)),dtype=np.int32)
for j in (3,4,5):
    for pos in combinations(range(10),j):
        ids = sum(C[k,tt[p]] for k,p in enumerate(pos,1))
        np.add.at(W[j],ids,1)
        if j==3:
            np.add.at(Wlow,(binid,ids),1)
np.cumsum(Wlow,axis=0,out=Wlow)
assert np.array_equal(Wlow[-1],W[3])

def colex3():
    return [(a,b,c) for c in range(2,65) for b in range(1,c) for a in range(b)]
trip = colex3()
# Each full majority seed contains all outsiders extending EACH feasible
# triple. Precompute the excluded A and B masks separately for every triple.
da,db = [],[]
empty3 = np.zeros(len(trip),dtype=np.int32)
for j,(a,b,c) in enumerate(trip):
    v = co[a]&co[b]&co[c]
    assert v.bit_count()==W[3][j]
    l = r = 0
    for i in bits(v):
        l |= oa[i]
        r |= ob[i]
    da.append(l)
    db.append(r)
    empty3[j] = (l&r).bit_count()

tripos = list(combinations(range(5),3))
common = np.zeros(1024,dtype=bool)
for s in range(1024):
    v = 31
    for j,pos in enumerate(tripos):
        if s>>j&1:
            v &= sum(1<<p for p in pos)
    common[s] = bool(v)
tab = np.array(trip,dtype=np.int32).T
stats = Counter()
samples = []
hist = Counter()
peak = (0,None)
for d in range(3,64):
    a,b,c = tab[:,:comb(d,3)]
    for e in range(d+1,65):
        p = (a,b,c,d,e)
        def ind(pos):
            return sum(C[k,p[h]] for k,h in enumerate(pos,1))
        rows = np.stack(np.broadcast_arrays(*(ind(pos) for pos in tripos)))
        vals = W[3][rows]
        size = vals.sum(axis=0,dtype=np.int32)
        for pos in combinations(range(5),4):
            size -= 3*W[4][ind(pos)]
        size += 6*W[5][ind(range(5))]
        assert np.all(size>=0)
        sig = sum((row>0).astype(np.int32)<<j for j,row in enumerate(vals))
        # If all feasible triples contain the same chord, turn 4/5 already
        # bounds EVERY intersecting subset, not just the full majority.
        non = np.flatnonzero(~common[sig])
        stats["panels"] += len(a)
        stats["empty"] += int(np.count_nonzero(size==0))
        stats["nonempty with a common triple coordinate"] += int(np.count_nonzero((size>0)&common[sig]))
        stats["noncommon"] += len(non)
        if not len(non):
            continue
        rr = rows[:,non]
        ub = size[non]
        cheap = ub>empty3[rr].max(axis=0)
        stats["noncommon full seeds needing combined rotation bound"] += int(cheap.sum())
        for h in np.flatnonzero(cheap):
            l = r = 0
            for j in rr[:,h]:
                l |= da[j]
                r |= db[j]
            if (l&r).bit_count()<ub[h]:
                stats["full noncommon seeds passing rotation"] += 1
                if len(samples)<8:
                    i = non[h]
                    samples.append(("full",tuple(ch[x] for x in (a[i],b[i],c[i],d,e)),int(ub[h])))
        # Necessary test for an arbitrary subset Y with positive gain:
        # each h in Y has loss(h)<|Y|. Repeatedly reduce the maximum |Y|
        # to the number of eligible triple occurrences (an overcount).
        # If all remaining feasible triples share a chord, use turns 4/5.
        active = np.flatnonzero(ub>losses.min())
        while len(active):
            upper = ub[active]
            binup = np.searchsorted(levels,upper)
            counts = Wlow[binup[None,:],rr[:,active]]
            ss = sum((row>0).astype(np.int32)<<j for j,row in enumerate(counts))
            new = np.minimum(upper,counts.sum(axis=0,dtype=np.int32))
            viable = (~common[ss])&(new>losses.min())
            stay = viable & (np.searchsorted(levels,new)==binup)
            for h in active[stay][:max(0,8-len(samples))]:
                i = non[h]
                samples.append(("subset",tuple(ch[x] for x in (a[i],b[i],c[i],d,e)),int(ub[h])))
            unresolved = int(stay.sum())
            stats["arbitrary subsets surviving common/loss sieve"] += unresolved
            if unresolved:
                for q,v in zip(*np.unique(binup[stay],return_counts=True)):
                    hist[int(levels[q])] += int(v)
                im = int(np.argmax(np.where(stay,new,-1)))
                if new[im]>peak[0]:
                    i = non[active[im]]
                    peak = (int(new[im]),tuple(ch[x] for x in (a[i],b[i],c[i],d,e)))
            it = viable & ~stay
            active = active[it]
            ub[active] = new[it]
    if d in (30,50):
        print("through fourth coordinate",d,dict(stats),"sec",round(monotonic()-start,1),flush=True)
assert stats["panels"]==comb(65,5)
print("EXHAUSTIVE 5-CHORD PANEL SWEEP",dict(stats),"residual upper histogram",sorted(hist.items()),
      "max residual upper and panel",peak,"examples",samples,"sec",round(monotonic()-start,1),flush=True)
```
