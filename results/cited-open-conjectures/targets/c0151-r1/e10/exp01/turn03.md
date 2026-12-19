```python
import itertools as it
import math
import tempfile
from pathlib import Path
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import numpy as np
import networkx as nx
import scipy.sparse as ss

work = Path("/tmp/k4_trace_audit_jqdcbcyv")
old = work.is_dir() and (work/"rows.npz").is_file()
if not old:
    work = Path(tempfile.mkdtemp(prefix="k4_trace_flags_"))
print("workspace:", work, "previous rows available:", old, flush=True)

def bit(i,j):
    a,b = sorted((i,j))
    return 1 << (b*(b-1)//2+a)
def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]

if not old:
    # Canonicalize only inside stable color classes; a twin class needs no search.
    @lru_cache(None)
    def orders(shape):
        gs = []
        start = 0
        for n,twin in shape:
            b = tuple(range(start,start+n))
            gs.append([b] if twin else list(it.permutations(b)))
            start += n
        return np.array([sum(v,()) for v in it.product(*gs)],dtype=np.int8)
    ii,jj = np.array(pairs(8)).T
    bits = 1 << np.arange(28)
    def canon(r):
        c = [x.bit_count() for x in r]
        while True:
            s = [(c[i],tuple(sorted(c[j] for j in range(8) if r[i]>>j&1))) for i in range(8)]
            d = {v:k for k,v in enumerate(sorted(set(s)))}
            new = [d[v] for v in s]
            if len(set(c)) == len(d):
                break
            c = new
        gs = [[i for i in range(8) if new[i]==k] for k in range(len(d))]
        def twins(b):
            i = b[0]
            return all(not ((r[i]^r[j]) & ~((1<<i)|(1<<j))) for j in b)
        p = np.array(sum(gs,[]))[orders(tuple((len(b),twins(b)) for b in gs))]
        return int(np.min(((np.array(r)[p[:,ii]] >> p[:,jj]) & 1) @ bits))
    graphs = set()
    for H in nx.graph_atlas_g():
        if len(H)!=7:
            continue
        r = [sum(1<<j for j in H[i]) for i in range(7)]
        tri = [(i,j,k) for i,j,k in it.combinations(range(7),3)
               if r[i]>>j&1 and r[j]>>k&1 and r[k]>>i&1]
        if any(r[i]&r[j]&r[k] for i,j,k in tri):
            continue
        forbidden = [sum(1<<i for i in t) for t in tri]
        for x in range(128):
            if any(x&t==t for t in forbidden):
                continue
            if any(r[i].bit_count()+(x>>i&1)<x.bit_count() for i in range(7)):
                continue
            graphs.add(canon([r[i]|((x>>i&1)<<7) for i in range(7)]+[x]))
    G = np.array(sorted(graphs),dtype=np.int64)
    alpha = [F(x) for x in ("9","30","-279/5","-135","1296/5","729/5","-1458/5")]
    C,den = [],[]
    for k in range(2,9):
        cyc = []
        for u in it.combinations(range(8),k):
            for p in it.permutations(u[1:]):
                if k>2 and p[0]>p[-1]:
                    continue
                q = (u[0],)+p
                cyc.append(sum({bit(q[i-1],q[i]) for i in range(k)}))
        b = np.array(cyc)
        den.append(len(cyc))
        C.append(np.concatenate([((g[:,None]&b)==b).sum(1) for g in np.array_split(G,64)]))
    c = [a/d for a,d in zip(alpha,den)]
    D = math.lcm(*(v.denominator for v in c))
    slack = 4*D-np.array(C).T @ np.array([int(v*D) for v in c])
    nt = sum(sum(((G&bit(i,j))!=0).astype(int) for i,j in it.combinations(u,2))==1
             for u in it.combinations(range(8),3))
    np.savez_compressed(work/"rows.npz",G=G,raw_slack=slack,scale=D,tight=nt==0,bad_triples=nt)

row = np.load(work/"rows.npz")
G = row["G"]
N = len(G)
assert N==6431
def mask_word(w):
    return sum(bit(i,j) for i,j in pairs(len(w)) if w[i]!=w[j])
def sizes(g):
    return tuple(sorted(map(len,{tuple(j for j in range(8) if i==j or not g&bit(i,j))
                                 for i in range(8)})))
freq = Counter(tuple(sorted(Counter(u).values())) for u in it.product(range(3),repeat=8))
weights = np.zeros(N,dtype=np.int64)
for h in np.flatnonzero(row["tight"]):
    weights[h] = freq[sizes(int(G[h]))]
assert weights.sum()==6561 and weights @ row["raw_slack"]==0

# Blocks: empty type with four private slots; ordered nonedge or edge with
# three private slots. A flag's name is its least edge mask fixing the roots.
meta = {}
for root in (0,2):
    k = (8+root)//2
    private = k-root
    p = pairs(k)
    full = np.arange(1<<len(p),dtype=np.int64)
    canon = full.copy()
    for perm in it.permutations(range(root,k)):
        q = tuple(range(root))+perm
        remap = sum(((full & bit(q[i],q[j]))!=0).astype(int)*bit(i,j) for i,j in p)
        canon = np.minimum(canon,remap)
    allowed = np.ones(len(full),dtype=bool)
    for u in it.combinations(range(k),4):
        clique = sum(bit(i,j) for i,j in it.combinations(u,2))
        allowed &= (full & clique)!=clique
    blocks = [0] if root==0 else [1,2]
    base,offset = {},{}
    tab = np.full(len(full),-1,dtype=np.int32)
    width = 0
    for b in blocks:
        ok = allowed if root==0 else allowed & ((full&1)==b-1)
        base[b] = np.unique(canon[ok])
        tab[ok] = np.searchsorted(base[b],canon[ok])
        offset[b] = width
        m = len(base[b])
        width += m*(m+1)//2
        fixed = () if root==0 else ((0,0) if b==1 else (0,1))
        v = np.zeros(m,dtype=np.int64)
        for word in it.product(range(3),repeat=private):
            v[tab[mask_word(fixed+word)]] += 1
        meta["base"+str(b)] = base[b]
        meta["null"+str(b)] = v
    def flag(q):
        raw = sum(((G & bit(q[i],q[j]))!=0).astype(np.int32)*bit(i,j) for i,j in p)
        a = tab[raw]
        assert a.min()>=0
        return a
    cols = []
    for R in it.permutations(range(8),root):
        free = tuple(i for i in range(8) if i not in R)
        o = 0 if root==0 else np.where(G & bit(*R),offset[2],offset[1]).astype(np.int32)
        subsets = list(it.combinations(free,private))
        lookup = {s:flag(R+s) for s in subsets}
        for s in subsets:
            other = tuple(i for i in free if i not in s)
            i,j = lookup[s],lookup[other]
            hi,lo = np.maximum(i,j),np.minimum(i,j)
            cols.append(o+hi*(hi+1)//2+lo)
    slots = len(cols)
    Z = np.stack(cols,axis=1)
    del cols
    mats = []
    for a in range(0,N,128):
        z = Z[a:a+128]
        rr = np.repeat(np.arange(len(z)),slots)
        part = ss.coo_matrix((np.ones(z.size,dtype=np.int32),(rr,z.ravel())),
                             shape=(len(z),width)).tocsr()
        mats.append(part)
    del Z
    M = ss.vstack(mats,format="csr")
    assert np.all(np.asarray(M.sum(axis=1)).ravel()==slots)
    for b in blocks:
        m = len(base[b])
        B = M[:,offset[b]:offset[b]+m*(m+1)//2].tocsr()
        ss.save_npz(work/("block%d.npz"%b),B)
        v = meta["null"+str(b)]
        expected = np.array([int(v[i])*int(v[j])*(1 if i==j else 2)
                             for j in range(m) for i in range(j+1)],dtype=np.int64)
        type_weight = F(1) if b==0 else F(b,3)
        common = F(6561*slots,int(v.sum())**2)*type_weight
        assert np.array_equal(np.asarray(weights@B).ravel()*common.denominator,
                              expected*common.numerator)
        meta["slots"+str(b)] = slots
        print("block",b,"order",m,"sampling denominator",slots,"nonzeros",B.nnz,
              "balanced kernel vector (index,count)",list(zip(np.flatnonzero(v).tolist(),v[v!=0].tolist())),
              "exact product check OK",flush=True)
np.savez_compressed(work/"flags.npz",**meta)
print("stored integer upper-triangle coefficient tables and ordered mask bases in",work)
```
