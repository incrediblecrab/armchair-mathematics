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

pc = np.array([s.bit_count() for s in range(16)],dtype=np.uint8)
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
orbit = sorted({tuple(sorted({int(p[i]) for p in per})) for i in range(96)})
rep = np.array([o[0] for o in orbit])
ow = np.array(list(map(len,orbit)))

# For each subset of incident marked faces, compute the exact seen mask
# for every assignment to all facial guards, including non-missing colors.
agg = {}
for h in range(6):
    C = np.array(list(product((1,2,4,8),repeat=h)),dtype=np.uint8).reshape(4**h,h)
    agg[h,0] = np.zeros(4**h,dtype=np.uint8)
    for s in range(1,1<<h):
        b = s & -s
        agg[h,s] = agg[h,s-b] | C[:,b.bit_length()-1]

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
        rain = [pc[np.bitwise_or.reduce(bits[list(f)],axis=0)]==3 for f in faces]
        for m in range(1<<len(faces)):
            inc = [0]*n
            good = np.ones(colors.shape[1],dtype=bool)
            h = 0
            for j,f in enumerate(faces):
                if m & (1<<j):
                    good &= rain[j]
                    for v in f:
                        inc[v] |= 1<<h
                    h += 1
            for v in range(jr+1,jl):
                if not inc[v]:
                    good &= pc[base[v]]>=min(3,len(nb[v]))
            ids = np.flatnonzero(good)
            valid = np.ones((len(ids),4**h),dtype=bool)
            for v in range(jr+1,jl):
                if inc[v]:
                    seen = base[v][ids,None] | agg[h,inc[v]][None,:]
                    valid &= pc[seen]>=min(3,len(nb[v])+inc[v].bit_count())
            k,g = np.nonzero(valid)
            q = ids[k]
            lm = base[jl][q] | agg[h,inc[jl]][g]
            rm = base[jr][q] | agg[h,inc[jr]][g]
            dst = ix[colors[d,q],colors[jr,q],rm]
            assert np.all(dst>=0)
            local = np.zeros((4,16,96),dtype=bool)
            local[colors[jl,q],lm,dst] = True
            rows = np.any(local[lb] & ok[:,:,None],axis=1)
            M = np.zeros((96,96),dtype=bool)
            for I in expand:
                M[I] |= rows
            yield (n,d,tid,m),M

exact,labels,spans,seen = [],[],[],{}
catalog = []
for n,d in [(6,1),(7,1),(7,2)]:
    for label,M in sectors(n,d):
        k = np.packbits(M).tobytes()
        if k not in seen:
            seen[k] = len(exact)
            exact.append(M)
            labels.append(label)
            spans.append({})
        i = seen[k]
        spans[i].setdefault(d,label)
        catalog.append((label,i))
E = np.array(exact)
del exact,seen
for p in per:
    assert np.array_equal(E[:,p,:][:,:,p],E)
print("literal 96-state relations, with unrestricted private colors:",
      len(catalog),"tiles;",len(E),"distinct matrices;",len(rep),"state orbits",flush=True)

fwd = np.packbits(E[:,rep,:],axis=2)
back = np.packbits(E.transpose(0,2,1)[:,rep,:],axis=2)
two = Counter()
best_pair = None
has2 = np.array([2 in ds for ds in spans])
for i,X in enumerate(fwd):
    tr = np.any((X & back)!=0,axis=2) @ ow
    js = np.flatnonzero(has2[i] | has2)
    two.update(map(int,tr[js]))
    j = int(js[np.argmin(tr[js])])
    if best_pair is None or tr[j]<best_pair[0]:
        best_pair = (int(tr[j]),i,j)
t,i,j = best_pair
pair = [spans[i][max(spans[i])],spans[j][max(spans[j])]]
print("two-sector distinct ordered matrix pairs with >=3 rim edges:",sum(two.values()),
      "trace range",(min(two),max(two)),"multiplicity at minimum",two[min(two)],
      "witness",pair,flush=True)

# Antichain closure directly in the literal 96-state relations, without
# mask weakening or any merging of satisfied masks. Symmetry only compresses
# storage: all 96 destination columns are retained for each representative row.
packed = np.zeros((len(E),96,16),dtype=np.uint8)
packed[:,:,:12] = np.packbits(E,axis=2,bitorder='little')
row = packed.view('<u8').reshape(len(E),96,2)
W = 16*len(rep)
def ky(r):
    return int.from_bytes(r.tobytes(),'little')

def reduce_min(D):
    keys = sorted(D,key=int.bit_count)
    if len(keys)<1200:
        K = {}
        for k in keys:
            if not any((h&k)==h for h in K):
                K[k] = D[k]
        return K
    A = np.frombuffer(b''.join(k.to_bytes(W,'little') for k in keys),
                      dtype=np.uint8).reshape(len(keys),W)
    B = np.unpackbits(A,axis=1,bitorder='little')
    cols = [int.from_bytes(c.tobytes(),'little') for c in
            np.packbits(B.T,axis=1,bitorder='little')]
    order = np.argsort(B.sum(axis=0))
    K = {}
    alive = (1<<len(keys))-1
    while alive:
        one = alive & -alive
        i = one.bit_length()-1
        K[keys[i]] = D[keys[i]]
        sup = alive
        for b in order[B[i,order]!=0]:
            sup &= cols[b]
            if sup==one:
                break
        alive ^= sup
    return K

pool = {ky(row[i,rep]):(i,) for i in range(len(E))}
assert len(pool)==len(E)
base = reduce_min(pool)
gens = [w[0] for w in base.values()]
lut = {}
for g in gens:
    table = np.zeros((12,256,2),dtype='<u8')
    for j in range(12):
        for v in range(1,256):
            bit = v & -v
            table[j,v] = table[j,v-bit] | row[g,8*j+bit.bit_length()-1]
    lut[g] = table
print("literal minimal generators",len(gens),"elapsed",round(time.monotonic()-start,1),flush=True)

def succ(D):
    keys = list(D)
    data = np.frombuffer(b''.join(k.to_bytes(W,'little') for k in keys),
                         dtype=np.uint8).reshape(len(keys),len(rep),16)
    out = {}
    for g in gens:
        tab = lut[g]
        dst = tab[0,data[:,:,0]]
        for j in range(1,12):
            dst |= tab[j,data[:,:,j]]
        for k,r in zip(keys,dst):
            out.setdefault(ky(r),D[k]+(g,))
        if len(out)>45000:
            out = reduce_min(out)
    return out

diag = [1<<(128*h+int(i)) for h,i in enumerate(rep)]
def trace(k):
    return sum(len(o) for o,u in zip(orbit,diag) if k&u)

def show(D):
    k = min(D,key=trace)
    w = D[k]
    P = E[w[0]].astype(np.uint8)
    for g in w[1:]:
        P = (P @ E[g].astype(np.uint8)!=0).astype(np.uint8)
    assert int(P.trace())==trace(k)
    print("minimum literal trace",trace(k),"tiles",[labels[g] for g in w],
          "return states",[st[int(i)] for i in np.flatnonzero(P.diagonal())],flush=True)

front = base
for length in (2,3):
    children = succ(front)
    front = reduce_min(children)
    print("length",length,"minimal products",len(front),flush=True)
    show(front)

basis = dict(front)
for length in range(4,51):
    children = succ(front)
    newbasis = reduce_min({**children,**basis})
    front = {k:w for k,w in newbasis.items() if k not in basis}
    basis = newbasis
    print("extension",length,"basis size",len(basis),"new minima",len(front),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not front:
        print("literal 96-state inductive closure; trace histogram of certificate basis",
              sorted(Counter(map(trace,basis)).items()),flush=True)
        show(basis)
        break
    if time.monotonic()-start>210:
        print("literal closure unfinished; previous normalized certificate still applies",flush=True)
        break
```
