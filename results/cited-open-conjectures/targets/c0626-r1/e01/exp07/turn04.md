```python
from itertools import permutations
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import Counter
import numpy as np

# Test a stronger base layer: if *every* M of weight 58 and cap 8
# admits a 36-witness, dilation handles every q=9d, d>=3.
# Indeed sum floor(m_v/d) >= ceil((72*d-4-15*(d-1))/d) >= 58.
L = 58
P = 3**np.arange(15, dtype=np.int64)
n = 3**15
wt = np.zeros(1, dtype=np.uint8)
for i in range(15):
    wt = np.concatenate((wt,wt+1,wt+2))
def sums(ids):
    C = np.zeros((4,len(ids)),dtype=np.int16)
    for i,p in enumerate(P):
        d = (ids//p%3).astype(np.int16)
        for j in range(4):
            if (i+1)>>j&1:
                C[j] += d
    return C
def close(T):
    for p in P:
        u = T.reshape(-1,3,p)
        u[:,1,:] |= u[:,0,:]
        u[:,2,:] |= u[:,1,:]

ids = np.flatnonzero(wt==12)
ok = np.zeros(n,dtype=bool)
ok[ids[np.all(sums(ids)%3==0,axis=0)]] = 1
close(ok)
sym = []
for pi in permutations(range(4)):
    dst = [sum((v>>j&1)<<pi[j] for j in range(4))-1 for v in range(1,16)]
    def tab(i,j):
        k = np.arange(3**(j-i))
        return sum(k//P[h-i]%3*P[dst[h]] for h in range(i,j))
    sym.append((tab(0,7),tab(7,15)))
A,B,W = {},{},{}
total = 0
for s in range(31):
    f = L-3*s
    if not 0<=f<=30:
        continue
    ids = np.flatnonzero(wt==s)
    bs = np.flatnonzero(wt==f)
    total += len(ids)*len(bs)
    ids = ids[~ok[ids]]
    if not len(ids):
        continue
    lo,hi = ids%P[7],ids//P[7]
    keep = np.ones(len(ids),bool)
    fixed = np.zeros(len(ids),np.int8)
    for u,v in sym:
        im = u[lo]+v[hi]
        keep &= ids<=im
        fixed += ids==im
    A[s],B[s],W[s] = ids[keep],bs,24//fixed[keep]
    assert W[s].sum()==len(ids)
del ok,ids,bs
ts = (8,9,10,7,6,5,4,3,2)
print("Weight",L,"total base vectors",total,"after pure scaling",
      sum(int(w.sum())*len(B[s]) for s,w in W.items()),flush=True)

with TemporaryDirectory() as tmp:
    for t in ts:
        for fine,targets in ((0,A),(1,B)):
            ids = np.flatnonzero(wt==(36-3*t if fine else t))
            C = sums(ids)
            if fine:
                ok = np.all(C%3==0,axis=0)
                ids,C = ids[ok],-C[:,ok]//3
            k = ((C%3).T@np.array([1,3,9,27],dtype=np.int16)).astype(np.uint8)
            for w in (0,1):
                take = k//64==w
                T = np.zeros(n,dtype=np.uint64)
                T[ids[take]] = np.uint64(1)<<(k[take]%64).astype(np.uint64)
                close(T)
                for s,sel in targets.items():
                    np.save(Path(tmp)/f"{s}_{t}_{fine}_{w}",T[sel])
                del T
    missed_total = 0
    for s in A:
        # A row a and column b are covered iff they have a common
        # signature (t,k). Intersect column bitsets down a tree of
        # rows, factoring out signatures common to an entire subtree.
        nb = len(B[s])
        full = (1<<nb)-1
        sigs = []
        for t in ts:
            for w in (0,1):
                def load(f):
                    return np.load(Path(tmp)/f"{s}_{t}_{f}_{w}.npy")
                U,Z = load(0),load(1)
                common = int(np.bitwise_or.reduce(U)&np.bitwise_or.reduce(Z))
                while common:
                    bit = common & -common
                    common -= bit
                    p = int.from_bytes(np.packbits((Z&np.uint64(bit))!=0,
                                           bitorder="little").tobytes(),"little")
                    sigs.append((p.bit_count(),full^p,(U&np.uint64(bit))!=0))
        sigs.sort(key=lambda e:e[0])
        if sigs:
            packed = np.packbits(np.column_stack([e[2] for e in sigs]),
                                 axis=1,bitorder="little")
            rows = [int.from_bytes(x.tobytes(),"little") for x in packed]
        else:
            rows = [0]*len(A[s])
        neg = [e[1] for e in sigs]
        del sigs
        weights,example = Counter(),{}
        for i,k in enumerate(rows):
            weights[k] += int(W[s][i])
            example.setdefault(k,int(A[s][i]))
        keys = sorted(weights)
        size = 1<<(len(keys)-1).bit_length()
        tree = [0]*size+keys+[keys[-1]]*(size-len(keys))
        for i in range(size-1,0,-1):
            tree[i] = tree[2*i]&tree[2*i+1]
        stack = [(1,full,0)]
        missed = 0
        first = None
        while stack:
            i,active,prev = stack.pop()
            m = tree[i]
            extra = m^prev
            while active and extra:
                j = extra.bit_length()-1
                active &= neg[j]
                extra ^= 1<<j
            if not active:
                continue
            if i>=size:
                if i-size<len(keys):
                    missed += weights[m]*active.bit_count()
                    if first is None:
                        a = example[m]
                        b = int(B[s][(active&-active).bit_length()-1])
                        first = tuple(map(int,3*(a//P%3)+b//P%3))
            else:
                stack.extend(((2*i,active,m),(2*i+1,active,m)))
        missed_total += missed
        print("coarse weight",s,"distinct row masks",len(keys),
              "no digit-split witness",missed,"first",first,flush=True)
        del neg,tree,weights,rows
    print("Weight-58 boxes still unresolved:",missed_total,"of",total)
```
