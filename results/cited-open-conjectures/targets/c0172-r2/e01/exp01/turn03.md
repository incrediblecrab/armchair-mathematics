```python
from functools import lru_cache
from itertools import permutations, product
from collections import Counter
import time
import numpy as np

start = time.monotonic()
@lru_cache(None)
def triang(i,j):
    if j <= i+1:
        return ((),)
    return tuple(tuple(sorted(L+R+((i,k,j),)))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))

pc = np.array([s.bit_count() for s in range(16)])
st = [(a,b,s) for a in range(3) for b in range(4) for s in range(16) if s & (1<<a)]
ix = np.full((3,4,16),-1,dtype=int)
for i,(a,b,s) in enumerate(st):
    ix[a,b,s] = i
left = np.array([i for i,(a,b,s) in enumerate(st) if a==0])
lb = np.array([st[i][1] for i in left])
ok = np.array([[(st[i][2]|t).bit_count()>=3 for t in range(16)] for i in left])
per = []
for pi in permutations(range(3)):
    p = pi+(3,)
    pm = [sum(1<<p[c] for c in range(4) if s&(1<<c)) for s in range(16)]
    per.append(np.array([ix[p[a],p[b],pm[s]] for a,b,s in st]))
expand = [np.ix_(p[left],p) for p in per]

def sectors(n,d):
    jr,jl = d+1,n-1
    colors = np.array([r+o for r in ([(0,1)] if d==1 else [(0,1,0),(0,1,2)])
                       for o in product(range(4),repeat=n-d-1)],dtype=np.uint8).T
    bits = np.array([1,2,4,8],dtype=np.uint8)[colors]
    for tid,faces in enumerate(triang(0,n-1)):
        nb = [set() for _ in range(n)]
        for f in faces:
            for v in f:
                nb[v].update(w for w in f if w!=v)
        base = [np.bitwise_or.reduce(bits[sorted(N)],axis=0) for N in nb]
        fm = [np.bitwise_or.reduce(bits[list(f)],axis=0) for f in faces]
        for m in range(1<<len(faces)):
            masks,degree = base.copy(),list(map(len,nb))
            good = np.ones(colors.shape[1],dtype=bool)
            for h,f in enumerate(faces):
                if m & (1<<h):
                    good &= pc[fm[h]]==3
                    for v in f:
                        masks[v] = masks[v] | (15^fm[h])
                        degree[v] += 1
            for v in range(jr+1,jl):
                good &= pc[masks[v]] >= min(3,degree[v])
            dst = ix[colors[d,good],colors[jr,good],masks[jr][good]]
            assert np.all(dst>=0)
            local = np.zeros((4,16,96),dtype=bool)
            local[colors[jl,good],masks[jl][good],dst] = True
            rows = np.any(local[lb] & ok[:,:,None],axis=1)
            M = np.zeros((96,96),dtype=bool)
            for I in expand:
                M[I] |= rows
            yield (n,d,tid,m),M

exact,labels,spans,seen = [],[],[],{}
for n,d in [(6,1),(7,1),(7,2)]:
    for label,M in sectors(n,d):
        k = np.packbits(M).tobytes()
        if k not in seen:
            seen[k] = len(exact)
            exact.append(M)
            labels.append(label)
            spans.append(set())
        spans[seen[k]].add(d)
assert len(exact)==678

# Direct exact traces for every two-sector word with at least three rim edges.
orb96 = sorted({tuple(sorted({int(p[i]) for p in per})) for i in range(96)})
r96 = [o[0] for o in orb96]
orbwt = np.array(list(map(len,orb96)))
E = np.array(exact)
forward = np.packbits(E[:,r96,:],axis=2)
back = np.packbits(E.transpose(0,2,1)[:,r96,:],axis=2)
two_counts = Counter()
for i,X in enumerate(forward):
    tr = np.any((X & back)!=0,axis=2) @ orbwt
    for j in range(len(exact)):
        if 2 in spans[i] or 2 in spans[j]:
            two_counts[int(tr[j])] += 1
print("two-sector distinct ordered matrix pairs admitting total rim length >=3:",
      sum(two_counts.values()),"trace range",min(two_counts),max(two_counts),
      "at minimum",two_counts[min(two_counts)],flush=True)

pick = [i for i,(_,_,s) in enumerate(st) if s==15 or s.bit_count()<=2]
small = [st[i] for i in pick]
post = np.array([[a==A and b==B and (s.bit_count()>=3 or (s&t)==t)
                  for A,B,t in small] for a,b,s in st],dtype=np.uint8)
P = [np.array([pick.index(int(p[i])) for i in pick]) for p in per]
orbit = sorted({tuple(sorted({int(p[i]) for p in P})) for i in range(60)})
rep = np.array([o[0] for o in orbit])
W = len(rep)*8
wt = np.uint64(1) << np.arange(60,dtype=np.uint64)
norm = (E[:,pick,:].astype(np.uint8) @ post)!=0
for p in P:
    assert np.array_equal(norm[:,p,:][:,:,p],norm)
rows = norm.astype(np.uint64) @ wt
def ky(r):
    return int.from_bytes(r.astype('<u8',copy=False).tobytes(),'little')

# Inclusion-minimal products. Column z of the bit index identifies all
# candidate matrices containing entry z; intersect to delete supersets.
def reduced(D):
    keys = sorted(D,key=int.bit_count)
    if len(keys)<1500:
        H = {}
        for k in keys:
            if not any((h&k)==h for h in H):
                H[k] = D[k]
        return H
    A = np.frombuffer(b''.join(k.to_bytes(W,'little') for k in keys),
                      dtype=np.uint8).reshape(len(keys),W)
    B = np.unpackbits(A,axis=1,bitorder='little')
    cols = [int.from_bytes(c.tobytes(),'little') for c in
            np.packbits(B.T,axis=1,bitorder='little')]
    order = np.argsort(B.sum(axis=0))
    H = {}
    alive = (1<<len(keys))-1
    while alive:
        i = (alive&-alive).bit_length()-1
        H[keys[i]] = D[keys[i]]
        sup = alive
        for b in order[B[i,order]!=0]:
            sup &= cols[b]
            if sup == 1<<i:
                break
        alive ^= sup
    return H

pool = {}
for i in range(len(rows)):
    pool.setdefault(ky(rows[i,rep]),(i,))
base = reduced(pool)
gens = [w[0] for w in base.values()]
assert len(gens)==30
print("normalized generator count",len(pool),"minimal",len(base),
      "representative rows",len(rep),"elapsed",round(time.monotonic()-start,1),flush=True)

lut = {}
for g in gens:
    table = np.zeros((8,256),dtype=np.uint64)
    for j in range(8):
        for v in range(1,256):
            bit = v & -v
            i = 8*j+bit.bit_length()-1
            table[j,v] = table[j,v-bit] | (rows[g,i] if i<60 else np.uint64(0))
    lut[g] = table

def succ(D):
    keys = list(D)
    data = np.frombuffer(b''.join(k.to_bytes(W,'little') for k in keys),dtype='<u8')
    data = data.reshape(len(keys),len(rep))
    chunks = [((data>>(8*j))&255).astype(np.uint8) for j in range(8)]
    out = {}
    for g in gens:
        t = lut[g]
        dst = t[0,chunks[0]]
        for j in range(1,8):
            dst |= t[j,chunks[j]]
        for k,r in zip(keys,dst):
            out.setdefault(ky(r),D[k]+(g,))
    return out

diag = [1<<(64*h+int(i)) for h,i in enumerate(rep)]
def trace(k):
    return sum(len(o) for o,u in zip(orbit,diag) if k&u)

def rawtr(w):
    A = E[w[0]].astype(np.uint8)
    for g in w[1:]:
        A = (A @ E[g].astype(np.uint8)!=0).astype(np.uint8)
    return int(A.trace())

def show(D):
    k = min(D,key=trace)
    w = D[k]
    print("minimum normalized trace",trace(k),"witness exact trace",rawtr(w),
          "tiles",[labels[g] for g in w],flush=True)

front = base
for length in (2,3):
    children = succ(front)
    front = reduced(children)
    print("length",length,"distinct products from preceding minima",len(children),
          "minimal",len(front),flush=True)
    show(front)

basis = dict(front)
for length in range(4,51):
    if min(map(trace,front))==0:
        print("ZERO at valid length",flush=True)
        break
    children = succ(front)
    if min(map(trace,children))==0:
        show(children)
        print("ZERO at valid length",flush=True)
        break
    union = {**children,**basis}
    newbasis = reduced(union)
    front = {k:w for k,w in newbasis.items() if k not in basis}
    basis = newbasis
    print("extension",length,"children",len(children),"basis",len(basis),
          "new minima",len(front),"elapsed",round(time.monotonic()-start,1),flush=True)
    if not front:
        print("INDUCTIVE CLOSURE; all mixed words length >=3 have positive trace",
              "basis witness lengths",sorted(Counter(map(len,basis.values())).items()),
              "basis normalized trace histogram",sorted(Counter(map(trace,basis)).items()),
              flush=True)
        show(basis)
        break
    if time.monotonic()-start>235:
        print("time budget; no closure claimed",flush=True)
        break
```
