```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import pickle
import numpy as np

work = Path("/tmp/egz-c44-25-evbs2i3f")
with (work/"folds.pkl").open("rb") as f:
    folds = pickle.load(f)

def partitions(n, sizes):
    def rec(left, j, prev):
        if j == len(sizes):
            yield ()
            return
        for ix in combinations(left, sizes[j]):
            m = sum(1 << i for i in ix)
            if j and sizes[j] == sizes[j-1] and m <= prev:
                continue
            for tail in rec(tuple(i for i in left if i not in ix), j+1, m):
                yield (m,) + tail
    return list(rec(tuple(range(n)), 0, 0))

def span_np(labels):
    out = np.zeros(1, dtype=np.uint8)
    for x in labels:
        out = np.concatenate((out, out ^ x))
    return out

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def precompute(odd):
    s,n = (7,7) if odd else (6,9)
    w = [1]*s + [2]*n + [3]*odd
    wt = np.zeros(1, dtype=np.int16)
    for v in w:
        wt = np.concatenate((wt, wt+v))
    masks = np.arange(1<<15, dtype=np.uint16)
    ix = []
    for b in range(1<<n):
        modes = []
        # Exactly one endpoint from each broken pair in b. If the odd
        # triple is also broken, select its single term of required colour.
        for broken_triple in range(1+odd):
            banned = (b << s) | (broken_triple << 14)
            length = wt + b.bit_count() + broken_triple
            modes.append(masks[((masks & banned)==0) & ((length % 8)==4)])
        ix.append(modes)
    return w, ix

def get_tables(labels, w, ix):
    lm = [m for m in range(1,256)
          if all(((x&m).bit_count() ^ wt) % 2 == 0 for x,wt in zip(labels,w))]
    assert len(lm)==1
    # Delete one pivot of the expanded-length parity functional.
    # This is an isomorphism on its kernel; parity itself is fixed
    # in each length test, so no sum information is lost.
    bit = lm[0] & -lm[0]
    h = tuple((x & (bit-1)) | ((x >> 1) & -bit) for x in labels)
    sums = span_np(h)
    tab = [[pack(np.bincount(sums[ii], minlength=128)==0) for ii in modes] for modes in ix]
    assert tab[0][0] & 1
    return h,tab

def bits(m):
    while m:
        v=m & -m
        yield v.bit_length()-1
        m-=v

def dset(L,p):
    z=list(bits(L))
    if len(z)>64:
        return (1<<128)-2
    ds = {p^x^y for x in z for y in z}
    return sum(1<<d for d in ds if d)

def compatible(A,B,C):
    if not (A and B and C): return False
    if B.bit_count()>C.bit_count(): B,C=C,B
    if A.bit_count()>B.bit_count(): A,B=B,A
    if B.bit_count()+C.bit_count()>128: return True
    b=list(bits(B))
    return any(C >> (x^y) & 1 for x in bits(A) for y in b)

all_data={}
for odd in (False,True):
    s,n=(7,7) if odd else (6,9)
    w,ix=precompute(odd)
    out=[]
    for sizes in ([(3,3,1),(3,2,2)] if odd else [(3,3,3)]):
        parts=partitions(n,sizes)
        assert len(parts)=={(3,3,3):280,(3,3,1):70,(3,2,2):105}[sizes]
        def zero(b,part):
            return len({(b&m).bit_count()%2 for m in part})==1
        ps=[(p,sum(1<<b for b in range(1<<n) if zero(b,p))) for p in parts]
        out.append((sizes,ps))
    summary={sizes:Counter() for sizes,_ in out}
    stored=[]
    for lab,_ in folds[odd]:
        h,tab=get_tables(lab,w,ix)
        no0=sum(1<<b for b,t in enumerate(tab) if not t[0])
        no1=sum(1<<b for b,t in enumerate(tab) if odd and not t[1])
        pc=h[s:s+n]
        edge={}
        for i,j in combinations(range(n),2):
            L=tab[(1<<i)|(1<<j)][0]
            # Complementation makes the joint endpoint switch a symmetry.
            assert all((L >> (x^pc[i]^pc[j])) & 1 for x in bits(L))
            edge[i,j]=dset(L,pc[i])
        groupmask={}
        for k in set(v for sizes,_ in out for v in sizes):
            for inds in combinations(range(n),k):
                d=(1<<128)-2
                for i,j in combinations(inds,2):
                    d &= edge[i,j]
                if odd:
                    for i in inds:
                        d &= dset(tab[1<<i][1],pc[i])
                groupmask[sum(1<<i for i in inds)]=d
        viable=[]
        for sizes,ps in out:
            hist=summary[sizes]
            old=len(viable)
            for part,z in ps:
                hist["colourings"]+=1
                if no0 & z or no1 & ~z: continue
                hist["all broken-set hole tests"]+=1
                D=tuple(groupmask[m] for m in part)
                if not compatible(*D): continue
                hist["compatible injective doubling"]+=1
                viable.append((part,D))
            if len(viable)>old:
                hist["fold representatives surviving"]+=1
        stored.append((h,tab,viable))
    all_data[odd]=stored
    print("odd",odd,[(sizes,dict(c)) for sizes,c in summary.items()],flush=True)
with (work/"breaks.pkl").open("wb") as f:
    pickle.dump(all_data,f)
```
