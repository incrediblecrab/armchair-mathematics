```python
from itertools import product
from math import comb, factorial
import numpy as np

def flag_ops(r):
    full = (1 << (r-1)) - 1
    T = [tuple(i+1 for i in range(r-1) if s >> i & 1) for s in range(full+1)]
    gaps = [tuple(v-u for u,v in zip((0,)+t,t)) for t in T]
    idx = {d:i for i,d in enumerate(gaps)}
    splits = []
    for d in gaps:
        pairs = []
        for v in product(*(range(k+1) for k in d)):
            w = tuple(k-i for k,i in zip(d,v))
            pairs.append((idx[tuple(filter(None,v))],idx[tuple(filter(None,w))]))
        splits.append(pairs)
    def mul(A,B):
        return [sum(A[i]*B[j] for i,j in p) for p in splits]
    def gamma(h):
        h = h.copy()
        for i in range(r-1):
            for m in range(full+1):
                if m & (1<<i):
                    h[m] -= h[m^(1<<i)]
        g = [0]*((r-1)//2+1)
        for s in range(1<<(r-2)):
            if not s & (s<<1):
                g[s.bit_count()] += h[full^s]
        return g
    def line(a):
        return [0 if t and t[-1]>2 else a if 1 in t else 1 for t in T]
    def plane(q):
        N = 1+q+q*q
        return [0 if t and t[-1]>3 else N*(q+1) if 1 in t and 2 in t else
                N if 1 in t or 2 in t else 1 for t in T]
    return mul,gamma,line,plane

def coefficients(G, power_axes):
    C = G.copy()
    for ax in range(C.ndim-1):
        v = C.swapaxes(0,ax)
        for k in range(1,len(v)):
            v[k:] = v[k:] - v[k-1:-1]
    # Convert the size parameters to ordinary shifted powers. Multiplicities
    # remain in the binomial basis. This certifies signs between integer sizes.
    for ax in power_axes:
        v = np.moveaxis(C,ax,0)
        n = len(v)
        den = factorial(n-1)
        M = np.zeros((n,n),dtype=object)
        falling = [1]
        for j in range(n):
            for k,c in enumerate(falling):
                M[k,j] = c*(den//factorial(j))
            falling = [u-j*w for u,w in zip([0]+falling,falling+[0])]
        h = np.tensordot(M,v,axes=(1,0))
        assert np.all(h % den == 0)
        C = np.moveaxis(h//den,0,ax)
    return C

def stats(p):
    return (p.flat[0], int(np.count_nonzero(p>0)), int(np.count_nonzero(p<0)),
            min(p[p>0]), sum(p.flat))

mul,gamma,line,plane = flag_ops(7)
G = np.empty((4,2,2,4),dtype=object)
for i,j,k in np.ndindex(G.shape[:-1]):
    G[i,j,k] = gamma(mul(plane(2+i),mul(line(2+j),line(2+k))))
C = coefficients(G,[0,1,2])
a,b,c,d = (C[...,i] for i in range(4))
print("Rank 7, powers of q-2,a-2,b-2. (Origin,#pos,#neg,minpos,sum)")
for name,p in [('g0',a),('-125g(-1/5)',-125*a+25*b-5*c+d),
               ('g(-1)',a-b+c-d),('g3',d)]:
    print(name,stats(p))
assert np.array_equal(C.sum(axis=(0,1,2)),G[1,1,1])

mul,gamma,line,plane = flag_ops(6)
active = [(i,j) for i in range(6) for j in range(6-i)]
raw = np.empty((len(active),6,11,3),dtype=object)
for A,Q in np.ndindex(6,11):
    L,P = line(2+A),plane(2+Q)
    L[0]=P[0]=0
    h = {}
    for z,(i,j) in enumerate(active):
        h[i,j] = ([1]+[0]*31 if not (i or j) else
                  mul(h[i,j-1],P) if j else mul(h[i-1,0],L))
        raw[z,A,Q] = gamma(h[i,j])
for m0,n0 in [(2,1),(3,0),(0,2)]:
    W = np.array([[[comb(m0+s,i)*comb(n0+t,j) for i,j in active]
                   for t in range(6)] for s in range(6)],dtype=object)
    G = (W @ raw.reshape(len(active),-1)).reshape(6,6,6,11,3)
    C = coefficients(G,[2,3])
    a,b,c = (C[...,i] for i in range(3))
    print("Rank 6, binomial m-%d,n-%d; powers a-2,q-2"%(m0,n0))
    for name,p in [('g0',a),('-9g(-1/3)',-9*a+3*b-c),('g2',c)]:
        print(name,stats(p))
    assert np.array_equal(C[:2,:2].sum(axis=(0,1,2,3)),G[1,1,1,1])
```
