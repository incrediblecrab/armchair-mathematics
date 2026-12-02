```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import json
import numpy as np

V = tuple(range(7))
F = 127
pc = int.bit_count

def tr(g):
    return tuple(sum(1 << i for i in V if g[i] >> j & 1) for j in V)

def cuts(g):
    adj = [0]*128
    for x in range(1,128):
        b = x & -x
        adj[x] = adj[x^b] | g[b.bit_length()-1]
    result = [[],[],[]]
    for s in range(128):
        k = pc(s)
        if k > 2:
            continue
        v = live = F ^ s
        while True:
            u = live ^ v
            if not adj[u] & v:
                result[k].append((u,v))
            if not v:
                break
            v = (v-1) & live
    return result

def regenerate():
    # If the runner uses fresh temporary directories, regenerate the orientation
    # orbits directly; the later bound does not require the turn-1 compression.
    holesets = [[(0,1),(2,3),(4,5)],[(0,1),(1,2),(3,4)],
                [(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(0,2),(1,2)]]
    arr = []
    idx = np.arange(1<<18,dtype=np.uint32)
    for holes in holesets:
        edges = [e for e in combinations(V,2) if e not in holes]
        pos = {e:i for i,e in enumerate(edges)}
        d = np.zeros((len(idx),7),np.int8)
        for k,(i,j) in enumerate(edges):
            t = ((idx>>k)&1).astype(np.int8)
            d[:,i] += 1-t
            d[:,j] += t
        m = 4-np.array([sum(i in e for e in edges) for i in V])+d
        valid = np.flatnonzero(((d>=2)&(d<=3)&(m>=0)&(m<=3)).all(axis=1))
        aut = []
        for p in permutations(V):
            if {tuple(sorted((p[i],p[j]))) for i,j in holes} != set(holes):
                continue
            bits = [1<<pos[tuple(sorted((p[i],p[j])))] for i,j in edges]
            aut.append((sum(t for t,(i,j) in zip(bits,edges) if p[i]>p[j]),bits))
        seen = set()
        for z in map(int,valid):
            if z in seen:
                continue
            ones = [i for i in range(18) if z>>i&1]
            for flip,mp in aut:
                seen.add(flip ^ sum(mp[i] for i in ones))
            g = [0]*7
            for k,(i,j) in enumerate(edges):
                if z>>k&1:
                    i,j=j,i
                g[i] |= 1<<j
            order = sorted(V,key=lambda i:(pc(g[i])==3,m[z,i],i))
            g = [sum(1<<j for j in V if g[i]>>order[j]&1) for i in order]
            arr.append((g,1))
        assert len(seen)==len(valid)
    return arr

try:
    with open("/tmp/oriented14-k9oq30ne.json") as f:
        inp = json.load(f)
except FileNotFoundError:
    inp = regenerate()
assert sum(w for _,w in inp)==2553

def describe(g,weight):
    g = tuple(g)
    P = sum(1<<i for i in V if pc(g[i])==2)
    assert P==7
    m = tuple(4-pc(x) for x in tr(g))
    mass = tuple(sum(m[i] for i in V if v>>i&1) for v in range(128))
    c = cuts(g)
    assert all(not u or not v for u,v in c[0])
    # With both deletions in this part the opposite part remains strong.
    bad = any((u and not u&P) or (v and mass[v]==0) for u,v in c[2])
    assert not any(pc(v)>=4 and mass[v]<=1 for u,v in c[2])
    # If the other cut has empty U, its V has mass >=7. Large sides
    # require this V to have size >=4; then the margins force >=2 exits.
    assert min(mass[F^(1<<i)] for i in V)>=7
    assert all(mass[v]>=5 for u,v in c[1] if pc(v)>=4)
    one = tuple(sorted(set((u&P,v,pc(u)) for u,v in c[1])))
    union = 0
    for u,v in c[1]:
        if u and v:
            union |= v
    weak = any(u and v for u,v in c[1])
    return g,m,mass,one,bad,weak,mass[union],weight

ds = [describe(g,w) for g,w in inp]
print("orientation orbits by (intrinsically fails 2+0 deletions, upper bound on heavy arcs with large witnesses):",
      sorted(Counter({}).items()) if not ds else
      sorted((key,sum(d[7] for d in ds if (d[4],d[6])==key))
             for key in {(d[4],d[6]) for d in ds}), flush=True)

@lru_cache(maxsize=32)
def matrices(rows,cols):
    # All forest masks, before testing the six matchings. Reuse across
    # matchings and across internal orientations with the same margins.
    order = sorted(V,key=lambda i:-rows[i])
    rem = list(cols)
    opts = [list(combinations([j for j in V if cols[j]],r)) for r in rows]
    out = []
    def visit(k,labels,bits):
        if k==7:
            out.append(bits)
            return
        i = order[k]
        for J in opts[i]:
            if any(not rem[j] for j in J):
                continue
            merged = {labels[j] for j in J}
            if len(merged)!=len(J):
                continue
            for j in J:
                rem[j]-=1
            if max(rem)<=6-k:
                ll = tuple(7+i if x in merged else x for x in labels)
                visit(k+1,ll,bits | (sum(1<<j for j in J)<<(7*i)))
            for j in J:
                rem[j]+=1
    visit(0,V,0)
    return np.array(out,dtype=np.uint64)

def rectangle(vb,va):
    return sum(va<<(7*i) for i in V if vb>>i&1)

def rects(a,b,perm):
    out = {}
    for pa,va,ua in a[3]:
        mapped = sum(1<<perm[i] for i in range(3) if pa>>i&1)
        for pb,vb,ub in b[3]:
            if mapped & pb:
                continue
            small = min(ua+pc(vb),ub+pc(va))
            if small==0 or a[2][va]+b[2][vb]>11:
                continue
            r = rectangle(vb,va)
            out[r] = out.get(r,False) or small>=4
    return out

def adjacency(a,b,perm,m):
    g = list(a[0])+[(x<<7)|((m>>(7*i))&127) for i,x in enumerate(tr(b[0]))]
    for i,j in enumerate(perm):
        g[i] |= 1<<(7+j)
    return g

def audit(g):
    full = (1<<14)-1
    pred = [sum(1<<i for i,r in enumerate(g) if r>>j&1) for j in range(14)]
    assert [pc(x) for x in g]==[3]*7+[4]*7 and [pc(x) for x in pred]==[4]*7+[3]*7
    results = []
    witnesses = {}
    def reach(u,s,skip=-1):
        reached = active = 1<<u
        while active:
            t = active & -active
            new = g[t.bit_length()-1] & ~(reached|s)
            if t==1<<u and skip>=0:
                new &= ~(1<<skip)
            reached |= new
            active = (active^t)|new
        return reached
    for k in range(3):
        for ss in combinations(range(14),k):
            s = sum(1<<i for i in ss)
            alive = full^s
            results.append(all(reach(i,s)==alive for i in range(14) if alive>>i&1))
    # Enumerate X directly, rather than assuming the reachable tail set
    # for a given separator has the largest possible smaller side.
    big = {}
    unions = [0]*(1<<14)
    for x in range(1,1<<14):
        t = x & -x
        unions[x] = unions[x^t] | g[t.bit_length()-1]
        if pc(x)>11:
            continue
        boundary = unions[x] & ~x
        if pc(boundary)!=3:
            continue
        for v in range(14):
            if not boundary>>v&1:
                continue
            tails = pred[v]&x
            if pc(tails)==1:
                e = (tails.bit_length()-1,v)
                s = boundary^(1<<v)
                witnesses[e]=(s,x)
                if min(pc(x),14-2-pc(x))>=4 and e[0]>=7>e[1]:
                    big[e]=(s,x)
    return results,witnesses,big

# First 32 inequivalent pairs up to exchange and reversal. Prioritize parts
# whose one-deletion cuts cover the highest total heavy margin. Use distinct
# reduced profiles so that redundant pairs do not consume the priority list.
profiles = {}
for d in ds:
    if not d[4]:
        profiles.setdefault((d[1],d[3]),d)
ranked = sorted(profiles.values(),key=lambda d:(-d[6],d[1],d[0]))
assert len(ranked)>=32 and ranked[0][5]
# Sort ties by index sum to include asymmetric as well as diagonal pairs.
pairs = sorted(((i,j) for j in range(32) for i in range(j+1)
                if ranked[i][5] or ranked[j][5]),
               key=lambda ij:(-min(ranked[i][6],ranked[ij[1]][6]) if False else
                              -min(ranked[ij[0]][6],ranked[ij[1]][6]),sum(ij),ij))[:32]
lut = np.array([pc(i) for i in range(256)],dtype=np.uint8)
hist = np.zeros(11,dtype=np.int64)
nf = 0
best = -1
for oi,(i,j) in enumerate(pairs):
    a,b = ranked[i],ranked[j]
    mats = matrices(b[1],a[1])
    for perm in permutations(range(3)):
        forbidden = sum(1<<(7*y+x) for x,y in enumerate(perm))
        m = mats[(mats & np.uint64(forbidden))==0]
        nf += len(m)
        rs = rects(a,b,perm)
        if 0 in rs:
            continue
        ok = np.ones(len(m),dtype=bool)
        covered = np.zeros(len(m),dtype=np.uint64)
        for r,large in rs.items():
            z = m & np.uint64(r)
            ok &= z!=0
            if large:
                covered |= np.where((z & (z-np.uint64(1)))==0,z,np.uint64(0))
        cov = covered[ok]
        if not len(cov):
            continue
        scores = lut[cov.view(np.uint8).reshape(-1,8)].sum(axis=1).astype(np.intp)
        hist += np.bincount(scores,minlength=11)
        rec = int(scores.max())
        if rec>best:
            best=rec
            mask = int(m[ok][scores.argmax()])
            g = adjacency(a,b,perm,mask)
            checks,w,big = audit(g)
            assert all(checks) and len(checks)==106 and len(big)==rec
            print("record: score, adjacency, deletion passes, large heavy witnesses (S,X), total critical arcs:",
                  rec,g,sum(checks),big,len(w),flush=True)
            if rec==10:
                assert len(w)==49
                print("HIT degree pairs",[(pc(g[x]),sum(r>>x&1 for r in g)) for x in range(14)],
                      "106 deletion checks",checks,"all witnesses",w,flush=True)
print("distinct local one-cut profiles after intrinsic screen:", len(profiles))
print("priority pairs, matchings, degree-valid forests, 3-strong by large-heavy witness score:",
      len(pairs),6*len(pairs),nf,hist.tolist(),flush=True)
```
