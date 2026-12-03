```python
from math import comb, floor, sqrt
from itertools import product
import numpy as np
from scipy.optimize import linprog
from collections import defaultdict

def walsh(b):
    h = np.arange(2**b)
    return np.array([[(-1)**((int(x)&s).bit_count()) for x in h]
                     for s in range(2**b)], dtype=np.int16)

def odd5():
    # The normalized Walsh coefficients on orientations have denominator 8 by
    # antipodality. For the mask of size 5 the coefficient divided by 3^j
    # is affine in the unanimity bits, where j counts unanimous blocks.
    # Its affine coefficients have denominator dividing 24, so at j>=3 the
    # Walsh coefficient is a multiple of 9/8: zero. Those vertices span.
    H = walsh(5)
    chunks = []
    for lo in range(0,65536,1024):
        v = (1-2*((np.arange(lo,lo+1024)[:,None]>>np.arange(16))&1)).astype(np.int16)
        w = np.column_stack((v,-v[:,::-1])) @ H
        chunks.append(w[w[:,31]==0])
    return np.vstack(chunks)

def deg2(b):
    # At degree 4 in original signs, orientation masks of size 3 or 4
    # have a constant normalized coefficient after division by 3^j.
    # Before eliminating them the orientation degree is <=4, so coefficients
    # are multiples of 1/8. At j=s, 3^s/8>1 rules out a nonzero constant.
    w = np.array([[-1],[1]],dtype=np.int16)
    for k in range(b):
        top = [s for s in range(2**k) if s.bit_count()==2]
        buckets = defaultdict(list)
        for a in range(len(w)):
            buckets[tuple(w[a,top])].append(a)
        chunks = []
        for g in buckets.values():
            a = w[g]
            p = (a[:,None,:]+a[None,:,:]).reshape(-1,2**k)
            q = (a[:,None,:]-a[None,:,:]).reshape(-1,2**k)
            chunks.append(np.column_stack((p,q)))
        w = np.vstack(chunks)
    return w

def try_lp(b,d,W):
    D = 2**b
    sizes = np.arange(D)
    wt = np.array([i.bit_count() for i in range(D)])
    active = sorted(set(wt[np.any(W!=0,axis=0)]))
    quantum = D//(2**(max(active)-1))
    # e_i=1 for a unanimous triple. At fixed e, orientations h are uniform.
    # Per-block symmetric Fourier factors in order 0,1,2,3 are respectively
    # 1, h*(1+2e), 4e-1, h*(2e-1). Hence W_S(e)/3^|e intersect S|
    # has ordinary degree <=floor((d-|S|)/2) in e (mixed differences).
    profiles = []
    keys = []
    probs = []
    for t in range(b+1):
        m = np.array([(int(i)&((1<<t)-1)).bit_count() for i in sizes])
        div = np.array([quantum*3**max(0,int(j)-(d-int(s))//2) if s in active else 1
                        for j,s in zip(m,wt)])
        A = W[np.all(W%div==0,axis=1)]
        K = [(s,j) for s in active for j in range(max(0,t-b+s), min(t,s)+1)]
        Z = np.column_stack([A[:,(wt==s)&(m==j)].sum(axis=1) for s,j in K])
        Z = np.unique(Z,axis=0)
        print('b,t,permitted orientation tables,orbit profiles:',b,t,len(A),len(Z))
        profiles.append(Z/D)
        keys.append(K)
        probs.append(comb(b,t)*3**(b-t)/4**b)

    ix = np.cumsum([0]+[len(z) for z in profiles])
    terms = [(s,u,v) for s in active for u in range(s+1) for v in range(b-s+1)
             if u+v <= (d-s)//2]
    N = ix[-1]+len(terms)
    rows, rhs = [],[]
    c,bal = np.zeros(N),np.zeros(N)
    for t,(K,Z) in enumerate(zip(keys,profiles)):
        sl = slice(ix[t],ix[t+1])
        row = np.zeros(N); row[sl]=1; rows.append(row); rhs.append(1)
        for l,(s,j) in enumerate(K):
            row = np.zeros(N)
            row[sl] = Z[:,l]/(3**j*comb(t,j)*comb(b-t,s-j))
            for a,(ss,u,v) in enumerate(terms):
                if s==ss:
                    row[ix[-1]+a] = -comb(j,u)*comb(t-j,v)
            rows.append(row); rhs.append(0)
            if s==1:
                c[sl] -= probs[t]*3**j*Z[:,l]
            if s==0:
                bal[sl] += probs[t]*Z[:,l]
    rows.append(bal); rhs.append(0)
    res = linprog(c,A_eq=np.array(rows),b_eq=rhs,
                  bounds=[(0,None)]*ix[-1]+[(None,None)]*len(terms), method='highs')
    print('relaxation:',res.message,'upper',-res.fun if res.success else None,
          'target',sqrt(d))
    if res.success:
        for t in range(b+1):
            ids = np.flatnonzero(res.x[ix[t]:ix[t+1]]>1e-8)
            print('  t',t,'mixture',[(round(res.x[ix[t]+i],4),
                  tuple(profiles[t][i])) for i in ids[:4]])
for b,d,make in [(5,7,odd5),(6,4,lambda:deg2(6))]:
    try_lp(b,d,make())
```
