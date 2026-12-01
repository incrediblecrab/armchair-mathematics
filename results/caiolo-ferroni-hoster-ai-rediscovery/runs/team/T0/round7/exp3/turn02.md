```python
from itertools import combinations
from collections import defaultdict
from math import comb
import numpy as np
import sympy as sp

T = {123,124,135,146,156,236,245,256,345,346}
C = (123,245,345)
base = sorted((T | {f + int(f % 10 == 6) for f in T} | {125}) - set(C))
faces = base + [100*i + 67 for i in range(1,6)]
b = len(base)
edges = {e:i for i,e in enumerate(combinations(range(1,8),2))}
masks = sorted((m for m in range(32) if m.bit_count() <= 3), key=lambda m:(m.bit_count(),m))
def label(m):
    return ''.join(str(i+1) for i in range(5) if m & (1<<i)) or '-'

# Every square minor of the original boundary matrix is bounded by
# 3^(21/2) by Hadamard, so reduction modulo this prime preserves all Q ranks.
pQ = 1000003
assert sp.isprime(pQ) and pQ*pQ > 3**21

def subset_ranks(p):
    piv = {}
    def col(f):
        i,j,k = map(int,str(f))
        return {edges[j,k]:1, edges[i,k]:p-1, edges[i,j]:1}
    def add(v):
        v = v.copy()
        while v:
            h = max(v)
            a = v[h]
            if h not in piv:
                inv = pow(a,-1,p)
                piv[h] = {i:x*inv % p for i,x in v.items()}
                return h
            for i,x in piv[h].items():
                y = (v.get(i,0)-a*x) % p
                if y:
                    v[i] = y
                else:
                    v.pop(i,None)
    for f in C:
        assert add(col(f)) is not None
    cols = [col(f) for f in faces]
    ranks = np.full(1<<len(cols),-1,dtype=np.int8)
    def visit(s, first, bridges):
        ranks[s] = len(piv)-len(C)
        for i in range(first,len(cols)):
            if i>=b and bridges==3:
                break
            h = add(cols[i])
            visit(s | (1<<i), i+1, bridges+int(i>=b))
            if h is not None:
                del piv[h]
    visit(0,0,0)
    return ranks.reshape(-1,1<<b)

def chow_from_mobius(rk):
    N = len(rk)
    n, r = N.bit_length()-1, int(rk[-1])
    s = np.arange(N)
    cl = s.copy()
    for i in range(n):
        bit = 1<<i
        cl[rk[s | bit] == rk] |= bit
    order = np.argsort(cl)
    flats, starts = np.unique(cl[order],return_index=True)
    lev = rk[flats]
    parity = np.array([1-2*(i.bit_count()%2) for i in range(N)],dtype=np.int64)
    H = np.zeros((r,len(flats)),dtype=np.int64)
    H[0] = np.add.reduceat(parity[order],starts) * (1-2*(lev%2))
    assert np.all(H[0]>0) and flats[0]==0 and flats[-1]==N-1

    # Group Theorem 4.1 by penultimate flat F. For fixed rank j, obtain
    # sum_F H_F mu(F,D) using mu(F,D) = sum_{Y>=F, cl(Y)=D} (-1)^|Y-F|.
    for j in range(r-1):
        a = max(j,1)
        low = lev==j
        z = np.zeros((a,N),dtype=np.int64)
        z[:,flats[low]] = H[:a,low] * parity[flats[low]]
        assert int(np.abs(z).max()) * N < 2**63
        for i in range(n):
            w = z.reshape(a,-1,2,1<<i)
            w[:,:,1,:] += w[:,:,0,:]
        assert int(np.abs(z).max()) * N < 2**63
        agg = np.add.reduceat(z[:,order]*parity[order],starts,axis=1)
        for k in range(j+2,r+1):
            high = lev==k
            coeff = (-1)**(k-j)*agg[:,high]
            assert np.all(coeff>=0)
            assert int(H.max()) + (k-j)*int(coeff.max()) < 2**63
            for d in range(1,k-j):
                H[d:d+a,high] += coeff
    h = list(map(int,H[:,-1]))
    assert h==h[::-1]
    rem = h.copy()
    g = []
    for i in range((r-1)//2+1):
        g.append(rem[i])
        for j in range(r-2*i):
            rem[i+j] -= g[-1]*comb(r-1-2*i,j)
    assert not any(rem) and min(g)>0
    return tuple(g)

data = {}
for field,p in (("F2",2),("Q",pQ)):
    master = subset_ranks(p)
    groups = defaultdict(list)
    for m in masks:
        rk = master[[s for s in range(32) if (s & m)==s]].ravel()
        assert rk.min()==0 and rk[-1]==11+bool(m)
        g = chow_from_mobius(rk)
        data[field,m] = g
        groups[g].append(label(m))
    for g,ms in groups.items():
        print(field, ','.join(ms), g, flush=True)

cuts = [(0,1),(1,1000),(1,32),(1,4),(1,1),(8,1)]
signed_min = []
for k,(a,bden) in enumerate(cuts):
    vals = [(-1)**k*sum(c*(-a)**i*bden**(5-i) for i,c in enumerate(g))
            for g in data.values()]
    signed_min.append(min(vals))
print("Min signed denominator-cleared G at cuts:",signed_min)
assert min(signed_min)>0
```
