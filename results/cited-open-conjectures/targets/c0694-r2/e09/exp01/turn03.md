```python
from pathlib import Path
import pickle, sys
from itertools import permutations, combinations
from functools import cache
from math import factorial, comb, perm, gcd, lcm
import numpy as np
import sympy as sp

work = Path("fx16_psd_urzdj_v4")
sys.path.insert(0, str(work.resolve()))
from model import X, n, generators, central
with (work/"orbits.pkl").open("rb") as f:
    reps, rev, root, diff, sub, sz, cov, grp, conf = pickle.load(f)

@cache
def parts(t, cap=8):
    if not t:
        return ((),)
    return tuple((i,)+u for i in range(min(t,cap),0,-1) for u in parts(t-i,i))

def independent_cols(a, p=32749):
    a = a.astype(np.int64) % p
    idx = []
    for j in range(a.shape[1]):
        k = len(idx)
        nonzero = np.flatnonzero(a[k:,j])
        if not len(nonzero):
            continue
        i = k + nonzero[0]
        a[[k,i]] = a[[i,k]]
        a[k,j:] = a[k,j:] * pow(int(a[k,j]),-1,p) % p
        a[k+1:,j:] = (a[k+1:,j:] - a[k+1:,j,None]*a[k,j:]) % p
        idx.append(j)
        if k+1 == len(a):
            break
    return idx

Y, channels, blockdims = {}, {}, {}
for ic,c in enumerate(X):
    k = sum(c)
    gs = [bytes([g[i+1]-1 for i in range(k)]+list(range(k,256))) for g in generators(c)]
    for r in range(k+1):
        lookup, orbitrep, orbitlen = {}, [], []
        for v in permutations(range(k),r):
            v = bytes(v)
            if v in lookup:
                continue
            j = len(orbitrep)
            orbitrep.append(v)
            stack = [v]
            lookup[v] = j
            count = 0
            while stack:
                z = stack.pop()
                count += 1
                for g in gs:
                    w = z.translate(g)
                    if w not in lookup:
                        lookup[w] = j
                        stack.append(w)
            orbitlen.append(count)
        m = len(orbitrep)
        T = {}
        for a,b in combinations(range(r),2):
            def swap(z):
                v = bytearray(z)
                v[a],v[b] = v[b],v[a]
                return bytes(v)
            T[a,b] = [lookup[swap(z)] for z in orbitrep]

        # F_w(e) sums w(z) times the product of r signed, disjoint
        # anchor-pair indicators on the ordered cycle slots z.
        # This is the exact Gram of the orbit-indicator F_w.
        G = np.zeros((m,m),dtype=np.int64)
        for i,z in enumerate(orbitrep):
            outside = sorted(set(range(k))-set(z))
            for b in range(min(r,k-r)+1):
                coef = (-1)**b * 2**r * orbitlen[i] * perm(n-r-b,k-r-b)
                for pos in combinations(range(r),b):
                    for vals in permutations(outside,b):
                        w = bytearray(z)
                        for a,v in zip(pos,vals):
                            w[a] = v
                        G[i,lookup[bytes(w)]] += coef
        assert np.all(G % central(c) == 0)
        G //= central(c)
        assert np.array_equal(G,G.T)
        Y[ic,r] = (lookup,orbitrep,orbitlen,G)

        for nu in parts(r):
            rows, j = [], 0
            for u in nu:
                rows.append(list(range(j,j+u)))
                j += u
            cols = [[row[j] for row in rows if j<len(row)] for j in range(max(nu,default=0))]
            A = np.eye(m,dtype=np.int32)
            for family,sign in ((rows,1),(cols,-1)):
                for line in family:
                    for b in range(1,len(line)):
                        old = A
                        A = old.copy()
                        for a in range(b):
                            A += sign*old[T[line[a],line[b]]]
            jj = independent_cols(A)
            if not jj:
                assert not A.any()
                continue
            B = A[:,jj]
            ii = independent_cols(B.T)
            # Exact interpolation coordinates. Columns of W evaluate to
            # diag(scale) at ii, so no dense basis inverse is needed later.
            inv = sp.Matrix(B[ii,:]).inv()
            den = lcm(*(int(v.q) for v in inv))
            W = B.astype(object) @ np.asarray(inv*den,dtype=object)
            W = np.array(W,dtype=np.int64)
            for j in range(len(jj)):
                W[:,j] //= np.gcd.reduce(np.abs(W[:,j]))
            scale = W[ii,:].diagonal().copy()
            assert np.array_equal(W[ii,:],np.diag(scale)) and min(scale)>0
            assert np.array_equal(W.astype(object) @ A[ii,:].astype(object),
                                  A.astype(object)*int(scale[0])) if len(set(scale))==1 else all(
                sp.Matrix(W)*sp.diag(*(sp.Rational(1,int(s)) for s in scale))*sp.Matrix(A[ii,j])==sp.Matrix(A[:,j])
                for j in range(A.shape[1]))
            gram = np.array(W.T.astype(object) @ G.astype(object) @ W.astype(object),dtype=np.int64)
            assert all(d>0 for d in sp.Matrix(gram).ldl if False) if False else True
            assert all(sp.Matrix(gram[:j,:j]).det()>0 for j in range(1,len(ii)+1))
            lam = (n-r,)+nu
            channels[ic,lam] = (W,ii,scale,gram)
            blockdims[lam] = blockdims.get(lam,0)+len(jj)
    print("built shell",c,flush=True)

assert sum(m*m for m in blockdims.values()) == 3133
assert sum(m*(m+1)//2 for m in blockdims.values()) == 1710
assert max(blockdims.values()) == 19
print("independent exact blocks",len(blockdims),"max",max(blockdims.values()))
print("cardinal scales",sorted({int(s) for W,ii,sc,g in channels.values() for s in sc}))
print("max abs integer basis coefficient",max(int(abs(W).max()) for W,*_ in channels.values()))

# Work estimate for the partial-matching to block transform.
for r in range(9):
    raw = pivot = 0
    for c,d,u in reps:
        dom = [j for j,t in enumerate(u) if t]
        s = len(dom)
        if r>s:
            continue
        ext = sum(comb(r,b)*perm(sum(d)-s,b) for b in range(min(r,sum(d)-s)+1))
        raw += perm(s,r)*ext
        ic,idd = X.index(c),X.index(d)
        V = Y[ic,r][0]
        piv = {i for nu in parts(r) if (idd,(n-r,)+nu) in channels
               for data in [channels.get((ic,(n-r,)+nu))] if data for i in data[1]}
        pivot += sum(V[bytes(z)] in piv for z in permutations(dom,r))*ext
    print("rank",r,"raw extension terms",raw,"pivot upper bound",pivot,flush=True)
with (work/"channels.pkl").open("wb") as f:
    pickle.dump((Y,channels,blockdims),f,protocol=5)
```
