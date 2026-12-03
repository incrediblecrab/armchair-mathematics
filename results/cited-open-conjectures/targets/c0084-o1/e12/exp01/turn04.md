```python
from array import array
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from struct import pack
from time import monotonic
import gc
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order

# Normal form in I_2(3) *_{<b>} I_2(4): alternating syllables from
# (a,ba) and (c,bc,cbc), with a terminal b-bit. Syllables use base 8.
@lru_cache(120000)
def step(g, s):
    p, e = g >> 1, g & 1
    if s == 1:
        return g ^ 1, 1-2*e, not e
    v, off = p & 7, 2*(s == 2)
    if not v or (v >= 3) != (s == 2):
        return (((p << 3) | (off+1+e)) << 1), 1, True
    i, m = v-off, 3+(s == 2)
    if not e:
        j, f, d, can = max(0,i-2), int(i >= 2), -1, False
    elif i+1 == m:
        j, f, d, can = m-2, 1, -1, False
    elif i+2 == m:
        j, f, d, can = m-1, 1, 1, False
    else:
        j, f, d, can = i+2, 0, 1, True
    u = p >> 3
    if j:
        u = (u << 3) | (off+j)
    return (u << 1) | f, d, can

@lru_cache(160000)
def trim(x, h, budget):
    nx = ((x >> 1).bit_length()+2)//3
    nh = ((h >> 1).bit_length()+2)//3
    cut = min(nx-1, nh-1-budget)
    if cut <= 0:
        return x, h
    sx, sh = 1+3*(nx-cut), 1+3*(nh-cut)
    if x >> sx != h >> sh:
        return None
    return x & ((1 << sx)-1), h & ((1 << sh)-1)

def weighted(k):
    tails, ti = [0], {0:0}
    def tid(g):
        v = ti.get(g)
        if v is None:
            v = ti[g] = len(tails)
            assert v < 1 << 20
            tails.append(g)
        return v
    ids, states = {0:0}, array("Q",[0])
    dst, lab, ptr, F = array("i"), bytearray(), array("i",[0]), array("i")
    for p,v in enumerate(states):
        W,Y,i,j,m,d = v&15,v>>4&15,v>>8&7,v>>11&7,v>>14&1,v>>15&3
        X,H = tails[v>>17&0xfffff],tails[v>>37]
        if i == k and m and j+1+2*d == k and X == H:
            F.append(p)
        for s in range(3):
            V,dw,can = step(W,s)
            Y1,dy,_ = step(Y,s)
            if dw < 0 or not can or dy < 0:
                continue
            for dx in range(1+(i < k)):
                ni = i+dx
                if dx:
                    X1 = X
                else:
                    X1,sg,_ = step(X,s)
                    if sg < 0:
                        continue
                # Distinguished embedding of Y; mark exactly one kept letter.
                for dj,mk in ((0,0),(0,1),(1,0)):
                    nj,nm = j+dj,m+mk
                    if nm > 1 or nj+1+2*d > k:
                        continue
                    if dj or mk:
                        H1,nd = H,d
                    else:
                        H1,sg,_ = step(H,s)
                        nd = d+(sg < 0)
                    budget = (k-nj-1)//2-nd
                    if budget < 0:
                        continue
                    if ni == k and nm and nj+1+2*nd == k and X1 != H1:
                        continue
                    pair = trim(X1,H1,budget)
                    if pair is None:
                        continue
                    a,b = pair
                    h = ((V&15) | ((Y if dj else Y1&15)<<4) | ni<<8 |
                         nj<<11 | nm<<14 | nd<<15 | tid(a)<<17 | tid(b)<<37)
                    q = ids.get(h)
                    if q is None:
                        q = ids[h] = len(states)
                        states.append(h)
                    dst.append(q)
                    lab.append(2*s+dx)
        ptr.append(len(dst))
    n = len(states)
    del states,ids,tails,ti
    step.cache_clear()
    trim.cache_clear()
    gc.collect()
    G = csr_matrix((np.ones(len(dst),np.int8),np.frombuffer(dst,np.int32),
                    np.frombuffer(ptr,np.int32)),shape=(n,n))
    R = G.transpose().tocsr()
    del G
    J = np.concatenate((R.indices,np.asarray(F,dtype=np.int32)))
    I = np.append(R.indptr,np.int32(len(J)))
    del R
    R = csr_matrix((np.ones(len(J),np.int8),J,I),shape=(n+1,n+1))
    live = np.sort(breadth_first_order(R,n,directed=True,return_predecessors=False))[:-1]
    del R,I,J
    assert live[0] == 0
    ix = np.full(n,-1,np.int32)
    ix[live] = np.arange(len(live),dtype=np.int32)
    dest = ix[np.frombuffer(dst,np.int32)].tolist()
    fin = {int(ix[p]) for p in F}
    rows = [tuple((lab[j],dest[j]) for j in range(ptr[p],ptr[p+1]) if dest[j]>=0)
            for p in live.tolist()]
    col = [int(p in fin) for p in range(len(rows))]
    size = len(set(col))
    while True:
        blocks = {}
        col = [blocks.setdefault((col[p],tuple(sorted((a,col[q]) for a,q in r))),
                                 len(blocks)) for p,r in enumerate(rows)]
        if len(blocks) == size:
            break
        size = len(blocks)
    out = [None]*size
    for p,r in enumerate(rows):
        if out[col[p]] is None:
            out[col[p]] = tuple(sorted((a,col[q]) for a,q in r))
    assert col[0] == 0
    print("neighbor machine", k, "reachable/live/weighted", n,len(rows),size,flush=True)
    return out, {col[p] for p in fin}

def digest(rows, outputs):
    h = sha256()
    for r,o in zip(rows,outputs,strict=True):
        h.update(pack("<"+"I"*(1+len(r)),o,*r))
    return h.hexdigest()

def detector(k):
    rows,F = weighted(k)
    vs = [((0,1),)]
    ids = {vs[0]:0}
    trans,output = [],[]
    for v in vs:
        output.append(min(k+1,sum(m for q,m in v if q in F)))
        moves = [{} for _ in range(6)]
        for q,m in v:
            for a,h in rows[q]:
                r = moves[a]
                r[h] = min(k+1,r.get(h,0)+m)
        row = []
        for r in moves:
            h = tuple(sorted(r.items()))
            q = ids.get(h)
            if q is None:
                q = ids[h] = len(vs)
                vs.append(h)
            row.append(q)
        trans.append(row)
    assert set(output) == {0,k,k+1}
    col, size = output[:], len(set(output))
    while True:
        blocks = {}
        col = [blocks.setdefault((col[p],*(col[q] for q in r)),len(blocks))
               for p,r in enumerate(trans)]
        if len(blocks) == size:
            break
        size = len(blocks)
    R,O = [None]*size,[None]*size
    for p,r in enumerate(trans):
        q = col[p]
        nr = tuple(col[t] for t in r)
        if R[q] is None:
            R[q],O[q] = nr,output[p]
        else:
            assert (R[q],O[q]) == (nr,output[p])
    assert col[0] == 0
    print("deterministic",k,"reachable/minimized",len(trans),size,
          "sha256",digest(R,O),flush=True)
    return R,O

t0 = monotonic()
R5,O5 = detector(5)
R3,O3 = detector(3)

# One shared canonical word. At each position the nested subwords may
# keep both, skip only in X, or skip in both X and Z. Conversely, every
# x <= z <= w has nested reduced embeddings in this fixed word for w.
alphabet = [(s,dx,dz) for s in range(3) for dx,dz in ((0,0),(1,0),(1,1))]
pairs = [(0,0)]
ids = {pairs[0]:0}
parent = [(-1,-1)]
depth = [0]
trans,output = [],[]
joint = Counter()
first = {}
for p,(u,v) in enumerate(pairs):
    a,b = O5[u],O3[v]
    joint[a,b] += 1
    first.setdefault((a,b),p)
    output.append(10*a+b)
    row = []
    for i,(s,dx,dz) in enumerate(alphabet):
        h = (R5[u][2*s+dx],R3[v][2*s+dz])
        q = ids.get(h)
        if q is None:
            q = ids[h] = len(pairs)
            pairs.append(h)
            parent.append((p,i))
            depth.append(depth[p]+1)
        row.append(q)
    trans.append(row)
print("nested closure states/arcs/radius",len(pairs),sum(map(len,trans)),max(depth),
      "output histogram",sorted(joint.items()),"sha256",digest(trans,output),flush=True)

# Verify the reachable relation as an inductive invariant, separately from
# the predecessor bookkeeping. The sorted-pair digest commits to its members.
S = set(pairs)
assert (0,0) in S
assert all((R5[u][2*s+dx],R3[v][2*s+dz]) in S
           for u,v in S for s,dx,dz in alphabet)
h = sha256()
for u,v in sorted(S):
    h.update(pack("<II",u,v))
print("closed-relation sha256",h.hexdigest(),
      "regular-x/positive-z accepting states",joint[5,4],flush=True)

def unpack(p):
    seq = []
    while parent[p][0] >= 0:
        p,i = parent[p]
        seq.append(alphabet[i])
    seq.reverse()
    w = "".join("abc"[s] for s,dx,dz in seq)
    x = "".join("abc"[s] for s,dx,dz in seq if not dx)
    z = "".join("abc"[s] for s,dx,dz in seq if not dz)
    return dict(w=w,x=x,z=z,
                Xdeleted=[i+1 for i,(_,dx,_) in enumerate(seq) if dx],
                Zdeleted=[i+1 for i,(_,_,dz) in enumerate(seq) if dz])
for key in ((5,3),(6,3),(6,4),(5,4)):
    if key in first:
        print("shortest representative",key,unpack(first[key]),flush=True)
print("elapsed",round(monotonic()-t0,2))
```
