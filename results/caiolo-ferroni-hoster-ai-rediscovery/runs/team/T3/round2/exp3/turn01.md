```python
from collections import defaultdict, Counter
from itertools import combinations
from fractions import Fraction
import networkx as nx
import numpy as np

def edges(g):
    return tuple(sorted(tuple(sorted(e)) for e in g.edges()))

def insert(buckets, g):
    tri = nx.triangles(g)
    key = tuple(sorted((d, tri[v], tuple(sorted(g.degree[w] for w in g[v]))) for v, d in g.degree()))
    if not any(nx.is_isomorphic(g, h) for h in buckets[key]):
        buckets[key].append(g)

# Any connected cubic graph contains an induced 3-vertex path or triangle.
# Remove that triple, then exhaust all ways to restore its missing incidences.
atlas = nx.graph_atlas_g()
cubic = defaultdict(list)
for h in atlas:
    if len(h) != 7 or max(dict(h.degree()).values()) > 3:
        continue
    deficit = [3-h.degree[i] for i in range(7)]
    if sum(deficit) == 5:
        internal, need = [(7,8),(8,9)], (2,1,2)
    elif sum(deficit) == 3:
        internal, need = [(7,8),(8,9),(7,9)], (1,1,1)
    else:
        continue
    def extend(i, added):
        if i == 3:
            g = h.copy()
            g.add_edges_from(internal + added)
            if nx.is_connected(g):
                insert(cubic, g)
            return
        for ns in combinations([v for v in range(7) if deficit[v]], need[i]):
            for v in ns:
                deficit[v] -= 1
            extend(i+1, added + [(7+i,v) for v in ns])
            for v in ns:
                deficit[v] += 1
    extend(0, [])
hosts = {10: sum(cubic.values(), [])}
assert len(hosts[10]) == 19

# Every connected simple host lifts to a connected simple cubic graph
# by splitting vertices of degree >=4 into two vertices of degree >=3.
for n in range(10,5,-1):
    bucket = defaultdict(list)
    for g in hosts[n]:
        for u,v in edges(g):
            if any(w in g[u] for w in g[v]):
                continue
            h = g.copy()
            h.remove_node(v)
            h.add_edges_from((u,w) for w in g[v] if w != u)
            insert(bucket, nx.convert_node_labels_to_integers(h, ordering="sorted"))
    hosts[n-1] = sum(bucket.values(), [])
for n in range(5,8):
    assert len(hosts[n]) == sum(len(g)==n and g.number_of_edges()==n+5 and
                                min(dict(g.degree()).values())>=3 and nx.is_connected(g)
                                for g in atlas)

def census_cuts(g, es):
    n = len(g)
    incident = [0]*n
    for j,(u,v) in enumerate(es):
        incident[u] |= 1<<j
        incident[v] |= 1<<j
    boundary = [0]*(1<<(n-1))
    cuts = []
    for s in range(1,len(boundary)):
        bit = s & -s
        b = boundary[s] = boundary[s^bit] ^ incident[bit.bit_length()-1]
        if b.bit_count() < 3:
            return None
        if b.bit_count()==3 and 3<=s.bit_count()<=n-3:
            cuts.append(b)
    # A size-three cut in a 3-edge-connected graph is a bond. With
    # minimum degree three, a shore of >=3 vertices contains a cycle.
    return cuts

def flat_layers(n, es, check=False):
    m = len(es)
    full = (1<<m)-1
    odd = np.zeros(1, dtype=np.int32)
    for u,v in es:
        odd = np.concatenate((odd, odd ^ ((1<<u)|(1<<v))))
    ids = np.arange(full+1, dtype=np.int32)
    count = (odd==0).astype(np.int32)
    support = np.where(odd==0, ids, 0)
    for j in range(m):
        for a,op in [(count,np.add),(support,np.bitwise_or)]:
            p = a.reshape(-1,2,1<<j)
            op(p[:,1,:],p[:,0,:],out=p[:,1,:])
    # Even subgraphs supported on B form the cycle space of G[B].
    # Their union equals B iff B is bridgeless.
    r = m+1-n
    L = [(full ^ ids[(support==ids) & (count==(1<<(r-k)))]) for k in range(r+1)]
    if check:
        rank = []
        for a in range(full+1):
            par = list(range(n))
            def root(v):
                while par[v]!=v:
                    v=par[v]
                return v
            c = n
            for j,(u,v) in enumerate(es):
                if not a>>j&1:
                    u,v = root(u),root(v)
                    if u!=v:
                        par[u]=v
                        c-=1
            rank.append(a.bit_count()+1-c)
        for k in range(r+1):
            assert set(L[k])=={a for a in range(full+1) if rank[a]==k and
                               all(rank[a|(1<<j)]>k for j in range(m) if not a>>j&1)}
    return L

def chow(L, both=False):
    r = len(L)-1
    F, H, inc = [], [], {}
    for k,layer in enumerate(L):
        f = np.zeros((len(layer),k+1),dtype=np.int64)
        h = f.copy()
        if k==0:
            f[:] = 1
        for j in range(k):
            I = (layer[:,None] & L[j]) == L[j]
            if both:
                inc[k,j] = I
            gap = k-j
            s = ((-1)**gap)*(I @ F[j])
            for p in range(gap+1):
                f[:,p:p+j+1] -= s
            h[:,gap:] += s
        h += f
        F.append(f)
        if k:
            assert not h[:,-1].any()
            h = h[:,:-1]
            assert np.array_equal(h,h[:,::-1])
        H.append(h)
    if not both:
        return tuple(map(int,H[-1][0]))
    # K H* = (zeta^rev)^sgn, where K=(F*)^{-1} in Prop. 4.6.
    U = [None]*(r+1)
    for k in range(r,-1,-1):
        gap = r-k
        h = np.zeros((len(L[k]),gap+1),dtype=np.int64)
        h[:,gap] = (-1)**gap
        for j in range(k+1,r+1):
            s = ((-1)**(j-k))*(inc[j,k].T @ U[j])
            for p in range(j-k+1):
                h[:,p:p+s.shape[1]] -= s
        if gap:
            assert not h[:,-1].any()
            h = h[:,:-1]
            assert np.array_equal(h,h[:,::-1])
        U[k] = h
    assert np.array_equal(U[0][0],H[-1][0])
    return H,U

def gamma(h):
    a = int(h[0])
    b = int(h[1])-5*a
    return (a,b,int(h[2])-10*a-3*b)

def disc(g):
    a,b,c = g
    return b*b-4*a*c

seed = nx.Graph()
seed.add_edges_from([(i,j) for i in (0,1) for j in (2,3,4)] +
                    [(i,j) for i in (5,6) for j in (7,8,9)] + [(2,7),(3,8),(4,9)])
minimum = {}
ties = Counter()
def record(key, value, data):
    if key not in minimum or value < minimum[key][0]:
        minimum[key] = (value,data)
        ties[key] = 1
    elif value == minimum[key][0]:
        ties[key] += 1

stats = Counter()
negative = []
for n in range(5,11):
    local = Counter()
    for g in hosts[n]:
        es = edges(g)
        cuts = census_cuts(g,es)
        if cuts is None:
            continue
        is_seed = n==10 and nx.is_isomorphic(g,seed)
        if is_seed:
            g = seed
            es = edges(g)
            cuts = census_cuts(g,es)
        marks = sorted({j for cut in cuts for j in range(len(es)) if cut>>j&1})
        local['hosts'] += 1
        local['cyclic_hosts'] += bool(cuts)
        local['cuts'] += len(cuts)
        local['marks'] += len(marks)
        L = flat_layers(n,es,check=is_seed)
        if marks:
            H,U = chow(L,True)
            h = tuple(map(int,H[6][0]))
        else:
            h = chow(L)
        gam = gamma(h)
        a,b,c = gam
        D = disc(gam)
        assert min(gam)>0
        ratio = Fraction(b*b,4*a*c)
        data = (n,es,h,gam,D)
        record("all_ratio",ratio,data)
        record("all_D",D,data)
        if D<0:
            negative.append(data)
        if not cuts:
            continue
        record("cyclic_ratio",ratio,data)
        record("cyclic_D",D,data)
        lh = {int(m): H[k][j] for k,layer in enumerate(L) for j,m in enumerate(layer)}
        uh = {int(m): U[k][j] for k,layer in enumerate(L) for j,m in enumerate(layer)}
        for e in marks:
            bit = 1<<e
            # Compute the two minors, and separately sum the interval products.
            ranks = {}
            for k,layer in enumerate(L):
                for m in layer:
                    ranks.setdefault(int(m)&~bit,k)
            ld = [np.array([m for m,k in ranks.items() if k==j],dtype=np.int32) for j in range(7)]
            hd = np.array(chow(ld))
            hc = uh[bit]
            base = hd + np.convolve(hc,[1,1])
            corr = np.zeros(6,dtype=np.int64)
            for m,lo in lh.items():
                if m and not m&bit and m|bit in uh:
                    prod = np.convolve(lo,uh[m|bit])
                    corr[1:1+len(prod)] += prod
            assert np.array_equal(base+corr,h)
            bg = gamma(base)
            z,u,v = gamma(corr)
            delta = D-disc(bg)
            assert z==0 and delta==2*bg[1]*u+u*u-4*a*v
            local['delta_minus' if delta<0 else 'delta_plus' if delta>0 else 'delta_zero'] += 1
            local['base_nonpositive_D'] += disc(bg)<=0
            markdata = (n,es,es[e],bg,(u,v),gam,disc(bg),D)
            record("min_delta",delta,markdata)
            record("neg_max_delta",-delta,markdata)
            record("min_u",u,None); record("neg_max_u",-u,None)
            record("min_v",v,None); record("neg_max_v",-v,None)
            if is_seed and es[e]==(2,7):
                print("SEED",data,"flat counts",list(map(len,L)),"marked",markdata,
                      "deletion",hd.tolist(),"contraction",hc.tolist(),"delta",delta,flush=True)
    stats.update(local)
    print("n",n,"pre-connectivity",len(hosts[n]),"results",dict(local),flush=True)
print("TOTAL",dict(stats),"negative",negative)
for k,(val,data) in minimum.items():
    print(k,str(val),"ties",ties[k],data)
```
