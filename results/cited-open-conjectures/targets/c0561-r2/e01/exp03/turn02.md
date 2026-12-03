```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

G = (0, 1, 3, 2)
pop = np.array([0, 1, 1, 2])

@lru_cache(None)
def chain_bound(p, q, d):
    # Symmetric chains on selected positive points and on omitted negative points.
    def chains(s):
        for h in range(s//2 + 1):
            yield h, s-2*h, comb(s,h) - (comb(s,h-1) if h else 0)
    total = 0
    for h, A, u in chains(p):
        for l, B, v in chains(q):
            r = d-h-l
            if r < 0:
                continue
            L, H = max(A,B), min(A,B)
            assert L >= r
            # Project away the long chain. Each short-chain position and actual
            # tag word is one chain, admissible somewhere iff admissible at step 0.
            keys = sum(comb(2,t) for y in range(min(H,r)+1)
                       for t in range(min(2,r-y)+1))
            total += u*v*keys
    assert total == comb(p+q+2,d)
    return total

def run(a,b,c,d,raw=False):
    n = a+b+c+2
    A,B,C = min(a,d),min(b,d),min(c,d)
    shape = (A+1,B+1,C+1,4)
    ids = np.arange(np.prod(shape),dtype=np.int32).reshape(shape)
    i,h,k,z = np.indices(shape).reshape(4,-1)
    j = B-h
    m = ids.size
    s,t = 2*m,2*m+1
    base = (np.array([comb(a,x) for x in range(A+1)])[i] *
            np.array([comb(b,x) for x in range(B+1)])[j] *
            np.array([comb(c,x) for x in range(C+1)])[k])
    steps = [(ids[:-1],ids[1:]),(ids[:,:-1],ids[:,1:]),
             (ids[:,:,:-1],ids[:,:,1:]),(ids[...,::2],ids[...,1::2]),
             (ids[...,:2],ids[...,2:])]
    u = np.concatenate([x.ravel() for x,y in steps])
    v = np.concatenate([y.ravel() for x,y in steps])
    W = sum(comb(n,x) for x in range(d+1))
    row = np.r_[u,m+u,np.full(m,s),m+ids.ravel()]
    col = np.r_[m+v,m+v,ids.ravel(),np.full(m,t)]
    cap = np.r_[np.full(2*u.size,W+1),np.ones(2*m,dtype=int)].astype(np.int32)
    net = csr_matrix((cap,(row,col)),shape=(t+1,t+1))
    net.sort_indices()
    src = slice(net.indptr[s],net.indptr[s+1])
    dst = net.indptr[m+1:2*m+1]-1
    assert np.all(net.indices[dst] == t)
    upper = chain_bound(a+c,b,d)
    widths = []
    for phase in range(4):
        center = np.array(G)[(i+phase)%4]
        w = base*(i+j+k+pop[z^center] <= d)
        assert int(w.sum()) == W
        net.data[src] = net.data[dst] = w
        f = maximum_flow(net,s,t)
        width = W-int(f.flow_value)
        widths.append(width)
        assert width <= upper, (a,b,c,d,phase,width,upper)
        if raw:
            res = net-f.flow
            res.eliminate_zeros()
            reach = np.zeros(t+1,dtype=bool)
            reach[breadth_first_order(res,s,directed=True,return_predecessors=False)] = True
            ix = np.flatnonzero((w>0)&reach[:m]&~reach[m:2*m])
            chosen = set(zip(i[ix],j[ix],k[ix],z[ix]))
            X = (1<<a)-1
            Y = ((1<<b)-1)<<a
            Z = ((1<<c)-1)<<(a+b)
            shift = n-2
            F,ball = [],[]
            for mask in range(1<<n):
                I,J,K,T = (mask&X).bit_count(),(Y&~mask).bit_count(),(mask&Z).bit_count(),mask>>shift
                if I+J+K+(T^G[(I+phase)%4]).bit_count() <= d:
                    ball.append(mask)
                if (I,J,K,T) in chosen:
                    F.append(mask)
            assert len(F)==width and len(ball)==W and set(F)<=set(ball)
            assert not any(x!=y and x&y==x for x in F for y in F)
            shattered_d = probes = 0
            for Q in range(1<<n):
                if Q.bit_count()==d+1:
                    probes += 1
                    g0 = G[((Q&X).bit_count()+phase)%4]
                    missing = (Q&(X|Z)) | (Q&((3^g0)<<shift))
                    assert all((mask&Q)!=missing for mask in ball)
                if Q.bit_count()==d:
                    shattered_d += len({mask&Q for mask in F}) == 1<<d
            print("literal check (a,b,c,d,phase,width,flow,missing probes,shattered d-probes):",
                  (a,b,c,d,phase,width,int(f.flow_value),probes,shattered_d),flush=True)
    return widths

run(2,2,4,4,True)
count = 0
print("Positive three-block sweep. Each record: width,bound,d,a,b,c,phase; best by exact ratio.")
for n in range(10,23):
    best = None
    for d in range(4,(n-2)//2+1):
        bound = comb(n,d)
        for a in range(1,n-3):
            for b in range(1,n-2-a):
                c = n-2-a-b
                widths = run(a,b,c,d)
                count += 4
                width = max(widths)
                row = (Fraction(width,bound),(width,bound,d,a,b,c,widths.index(width)))
                if best is None or row[0]>best[0]:
                    best = row
    print(n,best[1],"cumulative",count,flush=True)
print("All widths strictly below the target or equal; symmetric-chain bound agreed exactly in every case.")
```
