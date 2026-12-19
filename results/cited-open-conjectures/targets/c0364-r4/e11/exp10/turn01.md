```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ktt_parity_"))
src = r'''
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
import numpy as np

N = 8
def pack(parts):
    return sum(int(x) << (8*i) for i,x in enumerate(parts))
def unpack(x, n):
    return tuple((x >> (8*i)) & 255 for i in range(n))
def boundary(l,m,v):
    return pack(l) + (pack(m)<<64) + (pack(v)<<128)
def parts(b):
    return tuple(unpack(b >> s,8) for s in (0,64,128))
def parity(b):
    return sum(((b>>(8*i))&1)<<i for i in range(24))

# A hive in additive LR-triangle coordinates: digit 8*r+k is the
# number of letters k+1 in row r+1. Together with lambda these
# determine the usual hive by double partial sums, integrally.
@lru_cache(maxsize=12000)
def hives(b):
    l,m,v = parts(b)
    assert sum(l)+sum(m)==sum(v) and max(v)<128
    if any(x>y for x,y in zip(l,v)):
        return ()
    cells=[(r,c) for r in range(8) for c in range(v[r]-1,l[r]-1,-1)]
    idx={rc:i for i,rc in enumerate(cells)}
    steps=[(r,idx.get((r-1,c),-1),idx.get((r,c+1),-1))
           for r,c in cells]
    labels=[0]*len(cells)
    used=[0]*8
    units=tuple(tuple(1<<(8*(8*r+k)) for k in range(8)) for r in range(8))
    out=[]
    def visit(i,h):
        if i==len(steps):
            out.append(h)
            return
        r,above,right=steps[i]
        lo=labels[above]+1 if above>=0 else 0
        hi=labels[right] if right>=0 else r
        for k in range(lo,hi+1):
            if used[k]==m[k] or (k and used[k]>=used[k-1]):
                continue
            used[k]+=1
            labels[i]=k
            visit(i+1,h+units[r][k])
            used[k]-=1
    visit(0,0)
    return tuple(out)

def pieri():
    G=[]
    for p in range(9):
        for q in range(9):
            for j in range(max(0,p+q-8),min(p,q)+1):
                t=p+q-j
                l=tuple(int(r<p) for r in range(8))
                m=tuple(int(r<q) for r in range(8))
                v=tuple(int(r<j)+int(r<t) for r in range(8))
                b=boundary(l,m,v)
                if not b:
                    assert hives(b)==(0,)
                    continue
                rows=list(range(j))+list(range(p,t))
                h=sum(1<<(8*(8*r+k)) for k,r in enumerate(rows))
                assert hives(b)==(h,)
                G.append(((p,q,j),b,h))
    return G

def minimal(masks):
    basis={}
    for x in masks[:-1]:
        while x:
            k=x.bit_length()
            if k not in basis:
                basis[k]=x
                break
            x^=basis[k]
        else:
            return False
    return True  # total XOR already verified to be zero

def make_half(P,k):
    # Sort by parity signature, then lexicographically by generator indices.
    assert len(P)<=256
    if k==1:
        it=((p<<24)|i for i,p in enumerate(P))
    elif k==2:
        it=(((P[i]^P[j])<<24)|(i<<8)|j for i,j in combinations(range(len(P)),2))
    elif k==3:
        it=(((P[i]^P[j]^P[h])<<24)|(i<<16)|(j<<8)|h
            for i,j,h in combinations(range(len(P)),3))
    else:
        raise ValueError(k)
    a=np.fromiter(it,dtype=np.uint64)
    a.sort()
    return a

def decode(x,k):
    return tuple((x>>(8*i))&255 for i in reversed(range(k)))

def circuits(G,maxlen):
    P=[parity(b) for _,b,_ in G]
    nz=[i for i,p in enumerate(P) if p]
    for i,p in enumerate(P):
        if not p:
            yield (i,)
    for i in nz:
        yield (i,i)
    halves={}
    for size in range(2,maxlen+1):
        a=size//2
        d=size-a
        for k in (a,d):
            if k not in halves:
                halves[k]=make_half(P,k)
        L,R=halves[a],halves[d]
        key=(L>>np.uint64(24))<<np.uint64(24)
        first_allowed=((L&np.uint64(255))+np.uint64(1))<<np.uint64(8*(d-1))
        lo=R.searchsorted(key+first_allowed)
        hi=R.searchsorted(key+np.uint64(1<<24))
        for t in np.flatnonzero(lo<hi):
            left=decode(int(L[t]),a)
            for x in R[lo[t]:hi[t]]:
                ids=left+decode(int(x),d)
                if minimal([P[i] for i in ids]):
                    yield ids

def run(G,maxlen):
    hist=Counter()
    target=Counter()
    nonsplit=Counter()
    doubled={}
    best=None
    last=None
    def show(k):
        print("length",k,"base-count histogram",
              sorted((c,n) for (s,c),n in hist.items() if s==k),
              "base-three (distinct pair sums,H2):",
              sorted((c,n) for (s,c),n in target.items() if s==k),
              "nonsplits by base count:",
              sorted((c,n) for (s,c),n in nonsplit.items() if s==k),flush=True)
    for ids in circuits(G,maxlen):
        k=len(ids)
        if last is not None and last!=k:
            show(last)
        last=k
        S=sum(G[i][1] for i in ids)
        assert not parity(S)
        b=S>>1
        Z=sum(G[i][2] for i in ids)
        H=hives(b)
        c=len(H)
        assert c
        hist[k,c]+=1
        split=any(Z-a in H for a in H)
        if not split:
            nonsplit[k,c]+=1
            if best is None or c<best:
                best=c
                print("smallest nonsplit so far: c =",c,"summands",
                      [G[i][0] for i in ids],"boundary",parts(b),flush=True)
        if c==3:
            pair={a+d for a,d in combinations_with_replacement(H,2)}
            if b not in doubled:
                D=hives(S)
                assert pair.issubset(D) and Z in D
                doubled[b]=len(D)
            target[k,(len(pair),doubled[b])]+=1
            if doubled[b]>6:
                print("COUNTEREXAMPLE",parts(b),"summands",[G[i][0] for i in ids],
                      "H1,H2",c,doubled[b],"base arrays",H,"Z",Z,flush=True)
                return
    if last is not None:
        show(last)
    print("distinct base-three boundaries",len(doubled),
          "H2 histogram",sorted(Counter(doubled.values()).items()),flush=True)
'''
(work/"parity8.py").write_text(src)
print("helper directory:",work,flush=True)
import sys
sys.path.insert(0,str(work))
import parity8 as e
G=e.pieri()
print("verified nonzero Pieri hives:",len(G),
      "; omitted zero singleton has H(1)=H(2)=1",flush=True)
e.run(G,6)
```
