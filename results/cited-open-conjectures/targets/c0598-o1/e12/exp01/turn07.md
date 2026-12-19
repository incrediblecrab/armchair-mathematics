```python
from itertools import combinations
from collections import Counter
import numpy as np

# Mark a dominating biclique B=({0,3},{1,2}) in F_2^5.
# All seven nontrivial B-cosets must meet the connection set. Unlike
# the two-Clebsch search, edges within the two layers are now unknown.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def table(p):
    u = np.array([0], dtype=np.uint16)
    for j in p:
        u = np.concatenate((u, u | np.uint16(1<<j)))
    return u

raw = np.arange(65536,dtype=np.uint16)
X = np.array([table([i^t for i in range(16)]) for t in range(16)])
norm = X.min(axis=0)
P = []
for a,b in [(1,2),(2,1)]:
    for c in range(4,16):
        for d in range(4,16):
            if d>>2 == c>>2:
                continue
            p = [0]
            for t in (a,b,c,d):
                p += [i^t for i in p]
            P.append(table(p))
P = np.array(P)
assert len(P)==192
bset = [i for i in range(6,65536,2) if i&6==6 and
        all(i & (15<<j) for j in (4,8,12))]
M = raw[np.logical_and.reduce([(raw & (15<<j))!=0 for j in (0,4,8,12)])]
Ms,mw = np.unique(norm[M],return_counts=True)
def adj(b,m):
    low = [int(x) for x in X[:,b]]
    high = [int(x) for x in X[:,m]]
    return [l|(h<<16) for l,h in zip(low,high)]+[h|(l<<16) for l,h in zip(low,high)]

def has_path(G,k=6):
    def dfs(x,avail,left):
        if not left:
            return True
        f = avail & G[x]
        stay = avail & ~G[x]
        while f:
            q = f & -f
            if dfs(q.bit_length()-1,stay,left-1):
                return True
            f ^= q
        return False
    return dfs(0,(1<<len(G))-2,k-1)

# In an elementary abelian group the four triples of a two-dimensional
# linear subspace are translates, so use just one of these four.
triples = [(i,j) for i in range(1,32) for j in range(i+1,32) if j<(i^j)]
assert len(triples)==155

def cover(N,h):
    r = 0
    for i in bits(h):
        r |= N[i]
    return r

def exact_holes(G):
    H = set()
    def dfs(x,avail,used,k):
        if k>=3:
            for z in bits(G[x] & G[0] & ~used):
                if not G[z] & (used ^ 1 ^ (1<<x)):
                    H.add(used | 1<<z)
        if k<5:
            for y in bits(avail & G[x]):
                dfs(y,avail & ~G[x],used | 1<<y,k+1)
    dfs(0,(1<<32)-2,1,1)
    return {sum(1<<(i^t) for i in bits(h)) for t in range(32) for h in H}

co, wt = Counter(),Counter()
hard = []
bs = set()
full = (1<<32)-1
for b in bset:
    if b in bs:
        continue
    orbit = set(map(int,P[:,b]))
    bs.update(orbit)
    if has_path([int(x) for x in X[:,b]]):
        co['bad first layer (base orbits)'] += 1
        wt['bad first layer'] += len(orbit)*len(M)
        continue
    stab = P[P[:,b]==b]
    # Translation by 16^t of the choice of origin in the far layer,
    # and a linear relabeling stabilizing B and b.
    r = norm[stab[:,Ms]].min(axis=0)
    reps,inv = np.unique(r,return_inverse=True)
    weights = np.zeros(len(reps),dtype=np.int64)
    np.add.at(weights,inv,mw*len(orbit))
    lo = X[:,b].astype(np.uint32) | (1<<np.arange(16,dtype=np.uint32))
    hi = X[:,reps].astype(np.uint32)
    N = np.concatenate((lo[:,None] | (hi<<16), hi | (lo[:,None]<<16)))
    dom = np.zeros(len(reps),dtype=bool)
    for i,j in triples:
        dom |= (N[0]|N[i]|N[j])==full
    co['dominating triple'] += int(dom.sum())
    wt['dominating triple'] += int(weights[dom].sum())
    for z in np.flatnonzero(~dom):
        m,w = int(reps[z]),int(weights[z])
        G = adj(b,m)
        hood = [g|1<<i for i,g in enumerate(G)]
        if has_path(G):
            s = 'P6'
        elif not any(G[i]&G[0] for i in bits(G[0])):
            s = 'triangle-free'
        else:
            assert cover(hood,15)==full
            H = exact_holes(G)
            if any(h&1 and h.bit_count()==6 and cover(hood,h)==full for h in H):
                s = 'dominating C6'
            elif any(cover(hood,h)==full and
                     sorted((G[t]&h).bit_count() for t in bits(h))==[1,2,2,3]
                     for i,j,k in combinations(range(1,32),3)
                     for h in [1|(1<<i)|(1<<j)|(1<<k)]):
                s = 'dominating paw'
            else:
                s = 'hard triangle-biclique'
                # Exact witness sets: a root succeeds when it reaches any
                # residual rim vertex within G-N[0], in at most four steps.
                live = full ^ hood[0]
                ok = []
                hist = Counter()
                for a in range(32):
                    safe = live & ~hood[a]
                    h0 = 0
                    for h in H:
                        if not h & ~safe:
                            h0 |= h
                    f = seen = h0
                    for d in range(5):
                        hist[d] += f.bit_count()
                        f = live & cover(hood,f) & ~seen
                        seen |= f
                    assert not f
                    hist[-1] += (live & ~seen).bit_count()
                    ok.append(seen|hood[0])
                hard.append((b,m,w,hist,ok))
        co[s] += 1
        wt[s] += w
assert len(bs)==len(bset) and sum(wt.values())==len(bset)*len(M)
print('all labeled extensions',sum(wt.values()),'orbits by stage',dict(co),
      'labeled by stage',dict(wt),flush=True)
left = hard
while left:
    a,x = min(((a,x) for a in range(32) for x in range(1,32)),
              key=lambda q:sum((h[4][q[0]]>>q[1])&1 for h in left))
    new = [h for h in left if h[4][a] & 1<<x]
    if len(new)==len(left):
        break
    print('obligation v,x,a',(0,x,a),'orbits',len(left),'->',len(new),flush=True)
    left = new
print('joint survivors',[(b,m,w) for b,m,w,*_ in left],flush=True)
print('best ten (base,interface,weight,failures for first guard zero):',
      [(b,m,w,h[-1]) for b,m,w,h,_ in sorted(hard,key=lambda r:r[3][-1])[:10]])
```
