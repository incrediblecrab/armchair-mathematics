```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

def add(x,y):
    return (x%5+y%5)%5 + 5*((x//5+y//5)%5)
def sub(x,y):
    return (x%5-y%5)%5 + 5*((x//5-y//5)%5)
def mul(x,y):
    a,b,c,d=x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)
def digits(v):
    return [d for x in v for d in (x%5,x//5)]
def parity(p):
    return sum(a>b for a,b in combinations(p,2))%2

X=tuple(range(25))
A=(4,5,11,17,23)
B=(3,9,10,16,22)
data=[
    (8,(10,18,21,4,7),(6,20,17,3,14)),
    (6,(16,9,10,22,3),(5,11,23,4,17)),
]
W=[(x,mul(x,x),mul(x,mul(x,x))) for x in X]
C=np.array([[digits([mul(w,y) for w in W[x]]) for y in X] for x in X],dtype=np.int16)
freq=np.array(list(product(range(5),repeat=6)),dtype=np.int16)
rad=np.array([3125,625,125,25,5,1],dtype=np.int32)
pp=list(permutations(range(6)))
pm=np.array(pp)
sg=np.array([parity(p) for p in pp])
surv=np.ones(15625,dtype=bool)
squares={mul(x,x) for x in range(1,25)}
inv={x:next(y for y in range(1,25) if mul(x,y)==1) for x in range(1,25)}

for e,U,V in data:
    q={0:0,1:1,2:2,**dict(zip(A,U)),**dict(zip(B,V))}
    I=sorted(set(X)-q.keys())
    J=sorted(set(X)-set(q.values()))
    fixed=sorted(q)
    const=C[fixed,[q[x] for x in fixed]].sum(axis=0)
    assert all({add(y,e) for y in L}==set(L) for L in (U,V))
    assert all(not np.any(C[list(L),e].sum(axis=0)%5) for L in (A,B))
    # Deterministic coverage certificate: split the 12 free positions
    # 6+6 and enumerate both permutations, retaining odd completions.
    seen=np.zeros(15625,dtype=bool)
    trace=[]
    for F in combinations(J,6):
        G=sorted(set(J)-set(F))
        base={**q,**dict(zip(I,list(F)+G))}
        bp=parity([base[x] for x in X])
        lhs=C[np.array(I[:6])[None,:],np.array(F)[pm]].sum(axis=1)
        rhs=C[np.array(I[6:])[None,:],np.array(G)[pm]].sum(axis=1)
        for h in (0,1):
            m=(lhs[sg==h,None,:]+rhs[sg==(1^bp^h)][None,:,:]+const)%5
            seen[m.reshape(-1,6)@rad]=True
        trace.append(int(seen.sum()))
        if seen.all():
            break
    assert seen.all()
    print("e",e,"6+6 partitions used",len(trace),"coverage after first 8",trace[:8],
          "last partition",F,flush=True)

    def deltas(a,b,dy):
        return tuple(mul(sub(i,j),dy) for i,j in zip(W[a],W[b]))
    D=Counter()
    for a,b in product(A,B):
        for i,j in product((0,1),repeat=2):
            D[deltas(a,b,sub(add(q[b],j*e),add(q[a],i*e)))]+=(-1)**(i+j)
    D={v:n for v,n in D.items() if n}
    ds=np.array([digits(v) for v in D],dtype=np.int16)
    wt=np.array(list(D.values()),dtype=np.int16)
    dots=(freq@ds.T)%5
    counts=np.stack([(dots==i)@wt for i in range(5)])
    undetected=np.all(counts==counts[0],axis=0)
    surv &= undetected
    print("signed support",len(D),"undetected including trivial, alone and jointly:",
          int(undetected.sum()),int(surv.sum()),flush=True)

    # Independently normalize every tq in the four full odd rows.
    base={**q,**dict(zip(I,J))}
    if not parity([base[x] for x in X]):
        a,b=I[:2]
        base[a],base[b]=base[b],base[a]
    def moments(g):
        d=C[list(X),g].sum(axis=0)%5
        return tuple(int(a+5*b) for a,b in d.reshape(3,2))
    baseM=moments([base[x] for x in X])
    full=Counter()
    for i,j in product((0,1),repeat=2):
        Q=[add(base[x],i*e if x in A else j*e if x in B else 0) for x in X]
        assert sorted(Q)==list(X) and parity(Q)==1 and moments(Q)==baseM
        for a,b in combinations(X,2):
            g=Q.copy()
            g[a],g[b]=g[b],g[a]
            d=sub(g[1],g[0])
            r1=1 if d in squares else 5
            k=mul(d,inv[r1])
            r=[mul(inv[k],sub(y,g[0])) for y in g]
            assert k in squares and r[:2]==[0,r1]
            full[r1,r[2],k,moments(r)]+=(-1)**(i+j)
    expected={(1,2,1,tuple(add(x,y) for x,y in zip(baseM,v))):n for v,n in D.items()}
    assert {v:n for v,n in full.items() if n}==expected
    print("verified full four-row cancellation (1200 normalized terms)",flush=True)
assert np.flatnonzero(surv).tolist()==[0]
```
