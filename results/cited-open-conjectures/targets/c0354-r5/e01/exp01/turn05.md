```python
from math import comb
from functools import cache, lru_cache
from itertools import product, combinations_with_replacement
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

@cache
def L(m,h):
    return sum(comb(m,i) for i in range(min(m,h)+1))

# A short saturating-flow certificate for the proposed n=67 trade.
# P-exclusive groups in (x,y,a,b,c), x=X ones and y=Y omissions.
# Use the actual counts, not capped counts, when checking every edge.
groups = [[] for _ in range(5)]
right_actual = set()
for z in product(range(33),range(33),range(2),range(2),range(2)):
    x,y,a,b,c = z
    P = x+b+c >= 21 and y >= 20
    Q = x >= 20 and y+2-a-c >= 21
    if Q and not P:
        right_actual.add(z)
    if P and not Q:
        assert c == 1
        g = (0 if a == 0 else 1 if y == 20 else 2) if x == 19 else 3+b
        groups[g].append(z)

def partner(z):
    x,y,a,b,c = z
    return y,x,1-b,1-a,1-c

def conflict(z,v):
    x,y,a,b,c = z
    xx,yy,aa,bb,cc = v
    I = max(0,x+xx-32)+max(0,32-y-yy)+a*aa+b*bb+c*cc
    O = max(0,32-x-xx)+max(0,y+yy-32)+(1-a)*(1-aa)+(1-b)*(1-bb)+(1-c)*(1-cc)
    return I<8 or O<8

assert {partner(z) for G in groups for z in G} == right_actual
W = [sum(comb(32,x)*comb(32,y) for x,y,a,b,c in G) for G in groups]
A,B1,C,D,E = W
assert A == B1+C and D == E
F = [[0]*5 for _ in groups]
for i,j,w in ((0,3,D),(0,4,A-D),(4,2,2*D-A),(2,1,C-(2*D-A)),
              (1,1,B1-C+2*D-A)):
    assert w>0
    F[i][j] = F[j][i] = w
for i,j in product(range(5),repeat=2):
    if F[i][j]:
        assert all(conflict(z,partner(v)) for z in groups[i] for v in groups[j])
assert list(map(sum,F)) == W == list(map(sum,zip(*F)))
print("seed group weights",W,"symmetric flow (i,j,w), i<=j",
      [(i,j,F[i][j]) for i in range(5) for j in range(i,5) if F[i][j]],
      "total",sum(W),flush=True)

# Extend the exhaustive search to opposite-parity p,q at n=24 and
# same-parity p,q at n=25. Include all positive block sizes and placements.
@lru_cache(maxsize=64)
def grid(X,Y,h,l):
    cells = (X,Y,h,l,1,1)
    z = np.indices(tuple(m+1 for m in cells),dtype=np.int8).reshape(6,-1)
    w = np.ones(z.shape[1],dtype=np.int64)
    for m,row in zip(cells[:4],z[:4]):
        w *= np.array([comb(m,i) for i in range(m+1)],dtype=np.int64)[row]
    return z,w

def twins(M,w):
    _,idx,ids = np.unique(np.packbits(M,axis=1),axis=0,
                          return_index=True,return_inverse=True)
    ids = ids.reshape(-1)
    weights = np.zeros(len(idx),dtype=np.int64)
    np.add.at(weights,ids,w)
    return idx,ids,weights

start = monotonic()
for n in (24,25):
    cases = gains = input_at_B = splice_at_B = 0
    closest = None
    finished = []
    for p in range(2,(n-1)//2+1):
        for q in range(p,n-p):
            if (n-p-q)%2 != 1:
                continue
            if monotonic()-start > 267:
                print("time stop; completed (p,q)",finished,"n",n,
                      "cases,gains,input_at_B,splice_at_B",(cases,gains,input_at_B,splice_at_B),
                      "closest positive trade",closest,flush=True)
                raise SystemExit
            k = (n-p-q)//2
            sizes = {p+2*j:2*L(p+2*j,j)*L(q+2*(k-j),k-j) for j in range(k+1)}
            B = max(sizes.values())
            for d,f in combinations_with_replacement(sizes,2):
                for s,t in product(range(2),repeat=2):
                    for h in range(d-t+1):
                        l = f-d+h+t-s
                        X,Y = d-h-t,n-2-d+t-l
                        if min(l,Y)<0:
                            continue
                        cells = (X,Y,h,l,1,1)
                        z,w = grid(X,Y,h,l)
                        x,y,u,v,a,b = z
                        P = ((x+u+t*b >= (d+p)//2) &
                             (Y-y+l-v+(1-t)*(1-b) >= (n-1-d+q)//2))
                        Q = ((x+v+s*a >= (f+p)//2) &
                             (Y-y+h-u+(1-s)*(1-a) >= (n-1-f+q)//2))
                        assert int(w[P].sum())==sizes[d] and int(w[Q].sum())==sizes[f]
                        c = int(w[P & Q].sum())
                        left,right = P & ~Q,Q & ~P
                        U = sizes[d]+sizes[f]-c
                        opt = U
                        if left.any() and right.any():
                            Z,V = z[:,left].T,z[:,right].T
                            I = np.zeros((len(Z),len(V)),dtype=np.int8)
                            O = np.zeros_like(I)
                            for j,m in enumerate(cells):
                                vj = Z[:,j,None]+V[:,j]-m
                                I += np.maximum(vj,0)
                                O += np.maximum(-vj,0)
                            bad = (I<p)|(O<q)
                            lr,li,lw = twins(bad,w[left])
                            rr,ri,rw = twins(bad.T,w[right])
                            ii,jj = np.nonzero(bad[np.ix_(lr,rr)])
                            off = len(lw)
                            S,T = off+len(rw),off+len(rw)+1
                            net = coo_matrix((
                                np.r_[lw,np.full(len(ii),(1<<n)+1),rw],
                                (np.r_[np.full(off,S),ii,off+np.arange(len(rw))],
                                 np.r_[np.arange(off),off+jj,np.full(len(rw),T)])),
                                shape=(T+1,T+1)).tocsr()
                            fl = maximum_flow(net,S,T)
                            opt -= int(fl.flow_value)
                            if opt>B:
                                residual = net-fl.flow
                                residual.eliminate_zeros()
                                reach = np.zeros(T+1,dtype=bool)
                                reach[breadth_first_order(residual,S,return_predecessors=False)] = True
                                kl,kr = reach[li],~reach[off+ri]
                                keep = np.vstack((z[:,P & Q].T,Z[kl],V[kr]))
                                for i,zz in enumerate(keep):
                                    delta = keep[i:]+zz-np.asarray(cells)
                                    assert np.all(np.maximum(delta,0).sum(axis=1)>=p)
                                    assert np.all(np.maximum(-delta,0).sum(axis=1)>=q)
                                assert c+int(w[left][kl].sum()+w[right][kr].sum())==opt
                                print("WIN n,p,q,d,f,h,l,s,t",(n,p,q,d,f,h,l,s,t),
                                      "cells",cells,"B,opt",B,opt,
                                      "all retained actual one-count profiles",keep.tolist(),flush=True)
                                raise SystemExit
                        base = max(sizes[d],sizes[f])
                        assert base<=opt<=B
                        cases += 1
                        gains += opt>base
                        input_at_B += base==B
                        splice_at_B += opt==B
                        if opt>base and (closest is None or opt*closest[1]>closest[0]*B):
                            closest = (opt,B,base,(n,p,q,d,f,h,l,s,t))
            finished.append((p,q))
    print("exhausted",n,"(p,q) count",len(finished),
          "cases,gains,input_at_B,splice_at_B",(cases,gains,input_at_B,splice_at_B),
          "closest positive trade (opt,B,base,geometry)",closest,flush=True)
```
