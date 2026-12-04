```python
from itertools import product, permutations
from collections import defaultdict
from time import monotonic
import numpy as np

# Refine the q=9 test: permit breaking any number of complementary
# pairs at ONE vertex pair, not just using all selected pairs intact.
# Let p_i be the number of opposite pairs, u_i the unmatched majority.
# Then sum(p)=P and 0<=p_i<=8-u_i. A signed difference d_i consumes
# b_i=dist(d_i,[0,u_i]) pairs at i. After choosing |d_i| singles,
# precisely P-sum(b) pairs remain available. Thus an even-weight kernel
# vector d covers p if |d|_1<=36, b<=p and (36-|d|_1)/2+sum(b)<=P.

V = np.array(list(product(range(2),repeat=4)),dtype=np.int16)
T = np.array(list(product(range(9),repeat=4)),dtype=np.int16)
pow9 = np.array([729,81,9,1],dtype=np.int32)
def orient(o):
    return [15-i if o>>i&1 else i for i in range(8)]
def orbit(o):
    I = V[orient(o)]
    out = set()
    for perm in permutations(range(4)):
        base = I[:,perm] @ np.array([8,4,2,1])
        for f in range(16):
            img = base ^ f
            out.add(sum(1<<(15-int(v)) for v in img if v>=8))
    return out

def kernel(o):
    W=2*V[orient(o)]-1
    lhs=(T@W[:4]%9)@pow9
    rhs=(-T@W[4:]%9)@pow9
    buck=defaultdict(list)
    for i,k in enumerate(lhs.tolist()):
        buck[k].append(i)
    ix,jx=np.array([(i,j) for j,k in enumerate(rhs.tolist())
                    for i in buck.get(k,())]).T
    X=np.column_stack((T[ix],T[jx]))
    assert len(X)==9**4 and np.all((X@W)%9==0)
    return X

tail=np.zeros((9,)*6,dtype=np.uint8)
for ax in range(6):
    shape=[1]*6
    shape[ax]=9
    tail+=np.arange(9,dtype=np.uint8).reshape(shape)

def core(o):
    X=kernel(o)
    tot=X.sum(axis=1)
    K=(tot<=36)&(tot%2==0)
    Q=np.full((9,)*8,99,dtype=np.uint8)
    Q[tuple(X[K].T)]=(36-tot[K])//2
    for ax in range(8):
        np.minimum.accumulate(Q,axis=ax,out=Q)
    pieces=[]
    for i,j in product(range(9),repeat=2):
        s=tail+(i+j)
        bad=(s>=34)&(s<=60)&(s%2==0)&(2*Q[i,j]+s>68)
        # 2*99+60 can overflow uint8; compute the actual test in int16.
        bad=(s>=34)&(s<=60)&(s%2==0)&(2*Q[i,j].astype(np.int16)+s>68)
        ind=np.array(np.nonzero(bad),dtype=np.int8).T
        if len(ind):
            pieces.append(np.column_stack((np.full(len(ind),i,dtype=np.int8),
                                          np.full(len(ind),j,dtype=np.int8),ind)))
    U=np.concatenate(pieces)
    P=((68-U.sum(axis=1))//2).astype(np.int8)
    caps=8-U
    before=len(U)
    # Positive defect: allowing e broken pairs at j increases u_j by e.
    for j in range(8):
        for e in range(1,9):
            ix=np.flatnonzero(caps[:,j]>=e)
            if not len(ix): break
            key=list(U[ix].T)
            key[j]=key[j]+e
            wins=Q[tuple(key)]<=P[ix]-e
            caps[ix[wins],j]=e-1
    live=caps.sum(axis=1)>=P
    U,P,caps=U[live],P[live],caps[live]
    afterplus=len(U)
    del Q
    # Negative defect: d_j=-e, so its unique residue in [0,8] is 9-e.
    # Prefix-minimize the pair requirement over the OTHER seven capacities.
    for j in range(8):
        if not len(U): break
        rest=[k for k in range(8) if k!=j]
        for e in range(1,9):
            ix=np.flatnonzero(caps[:,j]>=e)
            if not len(ix): break
            t=tot-X[:,j]+e
            ok=(X[:,j]==9-e)&(t<=36)&(t%2==0)
            if not np.any(ok): continue
            B=np.full((9,)*7,99,dtype=np.uint8)
            B[tuple(X[ok][:,rest].T)]=e+(36-t[ok])//2
            for ax in range(7):
                np.minimum.accumulate(B,axis=ax,out=B)
            wins=B[tuple(U[ix][:,rest].T)]<=P[ix]
            caps[ix[wins],j]=e-1
        live=caps.sum(axis=1)>=P
        U,P,caps=U[live],P[live],caps[live]
    # Count precisely the residual allocations, including orientation ties.
    mult=defaultdict(int)
    for p,c in zip(P,caps):
        mult[int(p),tuple(sorted(map(int,c)))]+=1
    count=0
    for (p,c),w in mult.items():
        ways=[1]+[0]*p
        for h in c:
            ways=[sum(ways[max(0,t-h):t+1]) for t in range(p+1)]
        count+=w*ways[p]
    sample=None if not len(U) else (U[0].tolist(),int(P[0]),caps[0].tolist())
    print(o,"intact-only residual",before,"after positive defects",afterplus,
          "after both",len(U),"residual allocations",count,
          "first (u,P,remaining caps)",sample,flush=True)
    return len(U),count

start=monotonic()
todo=set(range(256))
cores=profiles=0
while todo:
    o=min(todo)
    O=orbit(o)
    todo-=O
    a,b=core(o)
    cores+=len(O)*a
    profiles+=len(O)*b
print("TOTAL oriented residual cores, allocations:",cores,profiles,
      "seconds",round(monotonic()-start,1),flush=True)
```
