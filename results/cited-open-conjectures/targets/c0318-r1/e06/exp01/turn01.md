```python
from collections import Counter
from functools import cache
from itertools import combinations
import gzip, hashlib, json, tempfile, time
import numpy as np
import scipy
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

start = time.monotonic()
n, limit = 11, 1430
D = [(a,b) for a in range(n) for b in range(a+1,n) if 1 < b-a < n-1]
bit = {d: 1 << i for i,d in enumerate(D)}
def chord(a,b):
    return bit.get(tuple(sorted((a % n,b % n))), 0)

@cache
def triang(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | chord(a,k) | chord(k,b)
                 for k in range(a+1,b) for x in triang(a,k) for y in triang(k,b))

all_masks = sorted(triang(0,n-1))
assert len(all_masks) == len(set(all_masks)) == 4862
assert all(x.bit_count() == 8 for x in all_masks)
rank = {x:i for i,x in enumerate(all_masks)}
ears = [chord(i-1,i+1) for i in range(n)]
fans = {sum(bit[d] for d in D if i in d) for i in range(n)}
universe = set(all_masks) - fans
assert len(universe) == 4851
maps = [[chord(s*a+t,s*b+t) for a,b in D] for s in (1,-1) for t in range(n)]
def images(x):
    inds = [i for i in range(len(D)) if x >> i & 1]
    return {sum(p[i] for i in inds) for p in maps}

orbits = {}
waiting = universe.copy()
while waiting:
    r = min(waiting)
    o = images(r)
    assert r == min(o) and o <= waiting
    orbits[r] = o
    waiting -= o
tips = {r:tuple(i for i,e in enumerate(ears) if r & e) for r in orbits}
order = sorted(orbits, key=lambda r:(len(tips[r]),r))
def split(P,i,j):
    a,b = (P & ears[i]) != 0, (P & ears[j]) != 0
    return P[a & b], P[a & ~b], P[~a & b], P[~a & ~b]
U = np.array(sorted(universe),dtype=np.int64)
print("versions", np.__version__, scipy.__version__, "orbits by ear count",
      sorted(Counter(map(len,tips.values())).items()), flush=True)
print("initial two-ear splits (both,first,second,neither):orbit counts",
      Counter(tuple(map(len,split(U[(U & r)!=0], *tips[r])))
              for r in order if len(tips[r])==2), flush=True)

def matching(A,B):
    if not len(A) or not len(B):
        return np.full(len(A),-1,dtype=int)
    g = csr_matrix((A[:,None] & B[None,:]) == 0)
    return maximum_bipartite_matching(g,perm_type="column")

def partition(parts,seed):
    both,A,B,Z = parts
    if seed:
        rng = np.random.default_rng(seed)
        A,B,Z = (rng.permutation(v) for v in (A,B,Z))
    m = matching(A,B)
    used = set(map(int,m[m>=0]))
    bins = [[int(v)] for v in both]
    for v,k in zip(A,m):
        bins.append([int(v),int(B[k])] if k>=0 else [int(v)])
    bins.extend([int(v)] for k,v in enumerate(B) if k not in used)
    unions = np.array([sum(b) for b in bins],dtype=np.int64)
    h = matching(Z,unions)
    left = []
    for z,k in zip(Z,h):
        if k>=0:
            bins[k].append(int(z))
            unions[k] |= z
        else:
            left.append(int(z))
    # An injection is sufficient, not necessary: a bin can take two
    # neither-ear masks if they are also disjoint from one another.
    extra = []
    for z in left:
        ok = np.flatnonzero((unions & z)==0)
        if ok.size:
            k = int(ok[0])
            bins[k].append(z)
            unions[k] |= z
        else:
            for k,b in enumerate(extra):
                if not any(z & v for v in b):
                    b.append(z)
                    break
            else:
                extra.append([z])
    return bins+extra, (len(used),int((h>=0).sum()),len(left),len(extra))

def verify(P,bins):
    flat = [v for b in bins for v in b]
    assert len(bins) <= limit and all(bins)
    assert len(flat) == len(P) and set(flat) == set(P)
    for b in bins:
        u = 0
        for v in b:
            assert (u & v) == 0
            u |= v

alive = universe.copy()
cert, stats = [], []
attempts = 0
stalls = {}
reason = "all peeled"
while alive:
    remaining = np.array(sorted(alive),dtype=np.int64)
    success = False
    stalls = {}
    for trial in range(3):
        for r in order:
            if r not in alive:
                continue
            if time.monotonic()-start > 235:
                reason = "time budget, not an exhausted sweep"
                break
            P = remaining[(remaining & r)!=0]
            assert r in P
            for i,j in combinations(tips[r],2):
                parts = split(P,i,j)
                seed = 0 if not trial else 1 + rank[r]*10000 + i*500+j*10+trial
                bins,ms = partition(parts,seed)
                attempts += 1
                stalls[r] = min(stalls.get(r,len(P)),len(bins))
                if len(bins) > limit:
                    continue
                verify(P,bins)
                cert.append([r,i,j,seed,bins])
                stats.append((rank[r],len(tips[r]),len(orbits[r]),len(P),
                              tuple(map(len,parts)),ms,len(bins)))
                alive -= orbits[r]
                if len(stats)<=3 or len(stats)%50==0:
                    print("step",len(stats),stats[-1],"remaining",len(alive),flush=True)
                success = True
                break
            if success:
                break
        if success or reason.startswith("time"):
            break
    if not success:
        if not reason.startswith("time"):
            reason = "three complete stalled sweeps"
        break

# Persist the actual bin masks, then replay from the saved bytes using only
# enumeration, dihedral images, and bitwise tests (no matching solver).
obj = {"n":n,"chords":D,"steps":cert,"residual":sorted(alive)}
data = json.dumps(obj,separators=(",",":")).encode()
with tempfile.NamedTemporaryFile(prefix="kalai11-",suffix=".json.gz",delete=False) as f:
    path = f.name
    with gzip.GzipFile(fileobj=f,mode="wb",mtime=0) as gz:
        gz.write(data)
with gzip.open(path,"rb") as f:
    saved = json.load(f)
assert saved["chords"] == list(map(list,D))
rem = universe.copy()
for r,i,j,seed,bins in saved["steps"]:
    assert r in rem and i<j and r & ears[i] and r & ears[j]
    verify([x for x in rem if x & r],bins)
    o = images(r)
    assert o <= rem
    rem -= o
assert rem == set(saved["residual"]) == alive
print("stop",reason,"orbits peeled",len(cert),"residual masks",len(rem),
      "attempts",attempts,"seconds",round(time.monotonic()-start,2))
print("orbit order (zero-based ranks among all masks)",[s[0] for s in stats])
print("by anchor ear count: (ears,steps,max bins)",
      [(k,sum(s[1]==k for s in stats),max(s[-1] for s in stats if s[1]==k))
       for k in sorted({s[1] for s in stats})])
if stats:
    hi = max(s[-1] for s in stats)
    print("worst bin count",hi,"first attaining step",next(s for s in stats if s[-1]==hi))
    print("certified overall bound including trivial residual bound",max(hi,len(rem)))
if rem:
    print("residual orbit count",sum(r in rem for r in order),
          "best attempted bin counts",sorted((v,rank[r]) for r,v in stalls.items())[:12])
    print("largest residual ear star",max(sum(bool(x & e) for x in rem) for e in ears))
print("replayed certificate",path,"uncompressed SHA256",hashlib.sha256(data).hexdigest())
```
