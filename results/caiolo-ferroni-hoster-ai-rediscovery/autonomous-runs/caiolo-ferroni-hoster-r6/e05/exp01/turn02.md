```python
from itertools import product
from fractions import Fraction
from math import comb
import numpy as np

def newton_certificate(c):
    r = sum(c)
    k = (r-1)//2
    d = tuple(c[i]+c[(i+1)%4] for i in range(4))
    # For m_i >= d_i, every flat has either a_i < d_i or a_i = m_i.
    # In a flag, choosing the largest partial subset in class i gives
    # a factor C(m_i,l_i), l_i < d_i; the nested choices inside it are
    # independent of m_i. Thus d_i values suffice for Newton expansion.
    shape = tuple(2*z for z in d)
    axes = np.ix_(*(np.arange(n) for n in shape))
    costs = []
    for U in range(16):
        I = sum(1<<i for i in range(4)
                if (U>>i)&1 and (U>>((i+1)%4))&1)
        cost = sum(c[i] for i in range(4) if (U>>i)&1)
        cost += sum(axes[i] for i in range(4) if not ((I>>i)&1))
        costs.append((I,cost))
    rank = np.full(shape,r)
    for I,cost in costs:
        rank = np.minimum(rank,cost)
    sat = np.zeros(shape,dtype=int)
    for I,cost in costs:
        sat |= np.where(rank==cost,I,0)
    levels = [rank==u for u in range(r+1)]

    width = (sum(shape).bit_length()+2)*(r+1)+2
    B = 1<<width
    bracket = [(B**i-1)//(B-1) for i in range(r+2)]
    F = np.zeros(shape,dtype=object)
    H = np.zeros(shape,dtype=object)
    F[(0,)*4] = H[(0,)*4] = 1
    weights = [[np.array([comb(b,a) for b in range(a+1,2*z)],
                         dtype=object).reshape(-1,1,1,1)
                for a in range(z)] for z in d]

    for u in range(r):
        total = np.zeros(shape,dtype=object)
        for mask in np.unique(sat[levels[u]]):
            sel = levels[u] & (sat==mask)
            z = np.zeros(shape,dtype=object)
            z[sel] = F[sel]
            for i in range(4):
                if not ((int(mask)>>i)&1):
                    v = np.moveaxis(z,i,0)
                    for a in reversed(range(d[i])):
                        v[a+1:] += weights[i][a]*v[a]
            total += z
        for e in range(1,r-u+1):
            sel = levels[u+e]
            w = total[sel] if e%2 else -total[sel]
            F[sel] += w*bracket[e+1]
            H[sel] += w*bracket[e]

    domain = tuple(slice(ci,None) for ci in c)
    assert np.all(rank[domain]==r)
    packed = H[domain]
    assert np.all(packed > 0) and np.all(packed < B**r)
    h = [(packed//(B**j)) % B for j in range(r)]
    assert all(np.array_equal(a,b) for a,b in zip(h,reversed(h)))
    gamma = []
    for j in range(k+1):
        gamma.append(h[j]-sum(comb(r-1-2*i,j-i)*g for i,g in enumerate(gamma)))
    known = {10:(264829,164575016,4824491137,20992444415,12918330074),
             12:(4063260,10320481562,812451604595,9925090412586,253e11,10636991831305)}
    m = tuple(di+(i%2==0) for i,di in enumerate(d))
    ix = tuple(mi-ci for mi,ci in zip(m,c))
    ref = known[r] if r==10 else (4063260,10320481562,812451604595,9925090412586,
                                   25268693958634,10636991831305)
    assert tuple(g[ix] for g in gamma)==ref

    # Low indices denote individual m_i=c_i,...,d_i-1.
    # High index d_i+j denotes coefficient of C(m_i-d_i,j).
    G = np.stack(gamma,axis=-1)
    for i,di in enumerate(d):
        v = np.moveaxis(G,i,0)
        start = di-c[i]
        diff = v[start:].copy()
        for j in range(di):
            v[start+j] = diff[0]
            diff = diff[1:]-diff[:-1]

    bases = tuple(slice(0,di-ci+1) for di,ci in zip(d,c))
    def cert(v):
        return bool(np.all(v>=0) and np.all(v[bases]>0))
    def counts(v):
        return (int(np.sum(v>0)),int(np.sum(v==0)),int(np.sum(v<0)),
                int(v[bases].min()))
    print("capacities",c,"Newton coefficients per evaluation",G[...,0].size,
          "chambers",G[...,0][bases].size,flush=True)
    print("endpoint counts (+,0,-,minimum chamber constant):",
          "Gamma(0)",counts(G[...,0]),"leading",counts(G[...,-1]),flush=True)
    breaks = ([Fraction(9),Fraction(2,5),Fraction(1,12),Fraction(0)] if r==10
              else [Fraction(9),Fraction(1,2),Fraction(1,8),Fraction(1,40),Fraction(0)])
    candidates = sorted({Fraction(a,b) for a in range(1,9) for b in range(1,513)},
                        key=lambda q:(q.numerator+q.denominator,q.denominator))
    found = []
    for j,(hi,lo) in enumerate(zip(breaks,breaks[1:]),1):
        best = None
        for q in candidates:
            if not lo < q < hi:
                continue
            a,b = -q.numerator,q.denominator
            v = G[...,-1].copy()
            den = 1
            for i in range(k-1,-1,-1):
                den *= b
                v = a*v + den*G[...,i]
            v *= (-1)**(k-j)
            if cert(v):
                found.append(-q)
                print("separator",-q,"signed homogeneous coefficient counts",counts(v),
                      flush=True)
                break
            penalty = int(np.sum(v<0))+int(np.sum(v[bases]<=0))
            if best is None or penalty<best[0]:
                best = (penalty,-q,counts(v))
        else:
            print("no coefficientwise separator in gap",j,"best",best,flush=True)
    print("certificate for ALL integer m_i>=c_i:",
          cert(G[...,0]) and cert(G[...,-1]) and len(found)==k-1,flush=True)

for c in ((1,2,3,4),(1,2,4,5)):
    newton_certificate(c)
```
