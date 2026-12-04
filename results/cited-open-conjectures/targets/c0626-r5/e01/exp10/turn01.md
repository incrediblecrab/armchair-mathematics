```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

# Digit 3*l+r denotes the boundary vector (l,r).
def add(i,j):
    return 3*((i//3+j//3)%3)+(i%3+j%3)%3

def subsets(labels):
    out=[(0,0)]
    for v in labels:
        out += [(u+1,add(s,v)) for u,s in out]
    return out

def exact_block(labels):
    private=[(1,0)]*2+[(2,0)]*2+[(0,1)]*2+[(0,2)]*2+[(0,0)]*4
    M=np.zeros((13,3,3),dtype=object)
    for mask in range(4096):
        I=[i for i in range(12) if mask>>i&1]
        if any(sum(private[i][j] for i in I)%3 for j in (0,1)):
            continue
        a=-sum(labels[i]//3 for i in I)%3
        b=sum(labels[i]%3 for i in I)%3
        M[len(I),a,b]+=1
    assert M.sum()==576
    return M

def exact_count(M,outer,m):
    D=np.eye(3,dtype=object)[None,:,:]
    for _ in range(m):
        E=np.zeros((len(D)+12,3,3),dtype=object)
        for d in range(13):
            E[d:d+len(D)]+=D@M[d]
        D=E
    return sum(D[6*m+3-u,s//3,-(s%3)%3] for u,s in subsets(outer))

sample=(1,3,4,8,2,6,5,7,0,1,3,4)
ends=(0,1,3,4,8)
M=exact_block(sample)
print("indexed example",sample,ends,[(m,exact_count(M,ends,m)) for m in (2,5,8)],flush=True)

# Fix two disjoint (+x,-x) pairs and two (+y,-y) pairs.
# Any union of these four pairs and the four private zeros is private-zero.
# Enumerate ALL boundary multisets for these weight-2 and weight-1 items.
T=list(combinations_with_replacement(range(9),4))
O=list(combinations_with_replacement(range(9),5))
outer=np.array([sum(1<<i for i in {9*u+3*(s//3)+(-(s%3)%3)
                      for u,s in subsets(o)}) for o in O],dtype=np.uint64)
B=np.zeros((len(T),5),dtype=np.int32)
for i,t in enumerate(T):
    for d,s in subsets(t):
        B[i,d]|=1<<s
shift=np.zeros((9,512),dtype=np.uint16)
plus=np.zeros((512,512),dtype=np.uint16)
for s in range(9):
    for h in range(1,512):
        bit=h&-h
        shift[s,h]=int(shift[s,h^bit])|(1<<add(s,bit.bit_length()-1))
for h in range(1,512):
    bit=h&-h
    plus[h]=plus[h^bit]|shift[bit.bit_length()-1]

ebits=np.array([[1<<(3*((-a)%3)+b) for b in range(3)] for a in range(3)])
def signature(D):
    out=np.zeros(len(D),dtype=np.uint64)
    for u in range(6):
        bits=(D.reshape(-1,9)>>(15-u))&1
        layer=bits @ (1<<np.arange(9,dtype=np.uint32))
        out|=layer.astype(np.uint64)<<(9*u)
    return out

cache={}
stats=[Counter(),Counter()]
examples=[[],[]]
phist=Counter()
for lo in range(0,len(T),8):
    Q=B[lo:lo+8]
    H=np.zeros((len(Q),len(T),13),dtype=np.uint16)
    for i in range(5):
        for j in range(5):
            H[:,:,2*i+j]|=plus[Q[:,i,None],B[None,:,j]]
    H=H.reshape(-1,13)
    A=np.zeros((len(H),3,3),dtype=np.uint32)
    R=A.copy()
    for d in range(13):
        e=((H[:,d,None,None]&ebits)!=0).astype(np.uint32)
        A|=e<<d
        R|=e<<(18-d)
    via=[]
    for k in range(3):
        F=A[:,:,k:k+1]
        G=A[:,k:k+1,:]
        V=np.zeros_like(A)
        for d in range(13):
            V|=((F>>d)&1)*(G<<d)
        via.append(V)
    D=via[0]|via[1]|via[2]
    # At state a, can we insert three blocks of total length 18?
    pump=((D&R.transpose(0,2,1))!=0).any(axis=2)
    phist.update(map(int,pump.sum(axis=1)))
    Z=D*(pump[:,:,None]|pump[:,None,:])
    for k in range(3):
        Z|=via[k]*pump[:,k,None,None]
    for idx,V in enumerate((D,Z)):
        keys,reps,counts=np.unique(signature(V),return_index=True,return_counts=True)
        for key,rep,cnt in zip(keys,reps,counts):
            key=int(key); cnt=int(cnt)
            if key&1:
                stats[idx]["empty_outer_suffices"]+=cnt
                continue
            if key not in cache:
                bad=np.flatnonzero((outer&np.uint64(key))==0)
                cache[key]=(len(bad),int(bad[0]) if len(bad) else None)
            nbad,oi=cache[key]
            if nbad:
                stats[idx]["blocks_with_failure"]+=cnt
                stats[idx]["block_outer_failures"]+=cnt*nbad
                if len(examples[idx])<5:
                    t=lo+int(rep)//len(T); j=int(rep)%len(T)
                    examples[idx].append((T[t],T[j],O[oi],nbad))
print("sizes: pair multisets, single multisets, outer multisets",len(T),len(T),len(O))
print("number of pumpable states per block",sorted(phist.items()))
print("m=2",dict(stats[0]),examples[0])
print("m=2 with repeatable 3-block insertion",dict(stats[1]),examples[1])
```
