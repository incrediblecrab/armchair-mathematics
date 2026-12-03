```python
import itertools as it
from collections import Counter
from functools import lru_cache
import numpy as np

# Test all mixed-block completions locally, rather than sampling matrices.
# Vertices 0..6 = Q, 7 = z, 8..14 = P. A side state (U,B) specifies
# high rows in X and low columns in Y; use the transposed state on the P side.
pc = np.array([i.bit_count() for i in range(32768)], dtype=np.int16)
a = np.arange(256)
sub = (a[:, None] >> np.arange(8)) & 1
states = [(u,b) for u in range(256) for b in range(128)
          if not u & b and (127 & ~(u|b)).bit_count() <= 2]
sid = np.full((256,128), -1, dtype=np.int16)
base = np.empty((len(states),256), dtype=np.int16)
g3 = np.empty_like(base)
g2 = np.empty_like(base)
weights = 1 << np.arange(7)
for s,(u,b) in enumerate(states):
    sid[u,b] = s
    # Number of eligible rows in subset a for each low column:
    # omit its own vertex, and omit U if the column belongs to B.
    counts = np.where((b >> np.arange(7)) & 1, pc[a & ~u,None], pc[a,None]) - sub[:,:7]
    assert counts.min() >= 0
    base[s] = np.minimum(counts,3).sum(axis=1)
    g3[s] = (counts>=3) @ weights
    g2[s] = (counts>=2) @ weights

@lru_cache(None)
def roles(pattern):
    maps = list(it.permutations(range(7),max(pattern)+1))
    ends = np.array([[m[p] for p in pattern] for m in maps])
    used = np.array([sum(1<<j for j in set(e)) for e in ends])
    twice = np.array([sum(1<<j for j in set(e) if list(e).count(j)==2) for e in ends])
    sig = np.zeros((128,len(maps)),dtype=np.uint16)
    for b in range(128):
        mask = (((b>>ends)&1) @ (1<<np.arange(len(pattern))))
        sig[b] = 1<<mask
    return used,twice,sig

@lru_cache(None)
def side(t,pattern):
    # For every assignment of labeled light endpoints, test exact bipartite
    # margins by all 256 row-subset flow inequalities.
    used,twice,sig = roles(pattern)
    slack = base - (sub @ np.array(t))[None,:]
    ans = np.zeros(len(states),dtype=np.uint16)
    for s in np.flatnonzero(slack.min(axis=1)>=0):
        tight = slack[s] < len(pattern)
        if tight.any():
            lost = pc[g3[s,tight,None] & used] + pc[g2[s,tight,None] & twice]
            ok = np.all(lost<=slack[s,tight,None],axis=0)
            ans[s] = np.bitwise_or.reduce(sig[states[s][1],ok],initial=0)
        else:
            ans[s] = np.bitwise_or.reduce(sig[states[s][1]])
    return ans

@lru_cache(None)
def compatible(l):
    lim = 1<<(1<<l)
    tab = np.zeros((lim,lim),dtype=bool)
    ids = np.arange(lim)
    for i in range(1<<l):
        for j in range(1<<l):
            if not (i&j):
                tab |= ((ids[:,None]>>i)&1).astype(bool) & ((ids>>j)&1).astype(bool)
    return tab

xs,ys = [],[]
v = np.arange(32768,dtype=np.int32)
for i,j in it.combinations(range(15),2):
    s = (1<<i)|(1<<j)
    x = v[((v&s)==0)&(pc[v]>=2)&(pc[v]<=11)]
    xs.append(x)
    ys.append(32767^(s|x))
X,Y = np.concatenate(xs),np.concatenate(ys)
xh,yh = (X&255).astype(np.uint8), ((Y>>8)|(Y&128)).astype(np.uint8)
sq,sp = sid[xh,Y&127],sid[yh,X>>8]
assert min(sq.min(),sp.min())>=0
size = pc[X]
del xs,ys,X,Y

def path8(s,branch=False):
    e = {(s+i,s+i) for i in range(4)} | {(s+i+1,s+i) for i in range(3)}
    if branch:
        e.remove((s+3,s+3))
        e.add((s+1,s+3))
    return e

def normalize(H,diag):
    # Delete the proposed high-high diagonal. Renumber ordinary Q and P
    # by heavy degree so that equivalent degree tables are cached.
    E = sorted(H-{diag})
    maps = []
    for sideindex in (0,1):
        z = diag[sideindex]
        order = sorted(set(range(8))-{z},key=lambda i:(sum(e[sideindex]==i for e in E),i))+[z]
        maps.append({i:j for j,i in enumerate(order)})
    return tuple(sorted((maps[0][i],maps[1][j]) for i,j in E))

def pack(E,dom):
    # At a common head, X shores are disjoint, and the 5 neighbors in
    # the augmented matrix are excluded except the witnessing tail.
    # Dually at a tail for Y. Propagate actual allowed integer sizes.
    d = [set(vals) for vals in dom]
    groups = [(axis,[e for e,ij in enumerate(E) if ij[axis]==v])
              for axis in (0,1) for v in range(8)]
    while all(d):
        changed = False
        for axis,group in groups:
            if len(group)<2:
                continue
            sign = 1 if axis else -1
            shift = 0 if axis else 13
            mins = [min(shift+sign*x for x in d[e]) for e in group]
            room = 10+len(group)-sum(mins)
            if room<0:
                return False
            for e,m in zip(group,mins):
                keep = {x for x in d[e] if shift+sign*x<=m+room}
                if keep!=d[e]:
                    d[e]=keep
                    changed=True
        if not changed:
            return True
    return False

light2 = [('2K2',(0,1),(0,1))]
light3 = [('3K2',(0,1,2),(0,1,2)),('fork+edge',(0,0,1),(0,1,2)),
          ('dual-fork+edge',(0,1,2),(0,0,1)),('P4',(0,0,1),(0,1,1))]

def test(H,diag,lights):
    E = normalize(H,diag)
    occ = np.zeros((256,256),dtype=np.int8)
    who = np.zeros_like(occ)
    for e,(i,j) in enumerate(E):
        pos = np.ix_(np.flatnonzero(sub[:,i]),np.flatnonzero(sub[:,j]))
        occ[pos] += 1
        who[pos] = e
    ix = np.flatnonzero(occ[xh,yh]==1)
    key = who[xh[ix],yh[ix]].astype(np.int16)*16+size[ix]
    q,p = sq[ix],sp[ix]
    tq,tp = [tuple(4-sum(e[k]==v for e in E) for v in range(8)) for k in (0,1)]
    results = []
    for name,rpat,cpat in lights:
        ok = compatible(len(rpat))[side(tq,cpat)[q], side(tp,rpat)[p]]
        counts = np.bincount(key[ok],minlength=16*len(E)).reshape(-1,16)
        dom = [list(map(int,np.flatnonzero(row))) for row in counts]
        stage = 'empty' if not all(dom) else 'packed' if pack(E,dom) else 'packing-fail'
        results.append((name,stage,int(ok.sum()),dom))
    return E,results

C6 = ({(i,j) for i in range(3) for j in (i,(i+1)%3)}
      | {(3,3),(4,3),(4,4),(5,4),(6,5),(6,6),(7,6),(7,7)})
C8 = {(i,j) for i in range(4) for j in (i,(i+1)%4)} | path8(4)
for label,H,L in [('C6+P5+P5',C6,light2),('C8+P8',C8,light3)]:
    # The cycle is edge-transitive under color-preserving symmetries.
    E,r = test(H,(0,0),L)
    print(label,'normalized arcs',E,flush=True)
    for name,stage,count,dom in r:
        print(name,stage,'locally completable (arc,cut) pairs',count,
              'shore domains',dom,flush=True)

for left,right in [(False,False),(True,False),(True,True)]:
    forest = path8(0,left)|path8(4,right)
    stats = Counter()
    ranges = {}
    keep = []
    for a,b in it.product(range(4),repeat=2):
        for bridge in [(a,4+b),(4+a,b)]:
            E,res = test(forest|{bridge},bridge,light3)
            for name,stage,count,dom in res:
                stats[name,stage] += 1
                ranges.setdefault(name,[]).append(count)
                if stage=='packed':
                    keep.append((bridge,name))
    print('joined trees, branched flags',left,right,'hist',dict(stats),
          'local pair ranges',{n:(min(z),max(z)) for n,z in ranges.items()},
          'packed survivors',keep,flush=True)
```
