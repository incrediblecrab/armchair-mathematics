```python
from itertools import combinations, product
from functools import reduce
from math import gcd
from collections import Counter
import numpy as np

horn = {1: []}
for n in range(2, 9):
    horn[n] = []
    for r in range(1, n):
        subs = list(combinations(range(n), r))
        t = np.array([[s[j]-j for j in reversed(range(r))] for s in subs])
        sz = t.sum(1)
        a,b,c = np.where(sz[:, None, None]+sz[None, :, None] == sz[None, None, :])
        val = {I:t[:, I].sum(1) for triple in horn[r] for I in triple}
        for I,J,K in horn[r]:
            ok = val[I][a]+val[J][b] >= val[K][c]
            a,b,c = a[ok],b[ok],c[ok]
        horn[n].extend((subs[i],subs[j],subs[k]) for i,j,k in zip(a,b,c))
assert len(horn[8]) == 8752

def det(mat):
    a = [list(map(int,r)) for r in mat]
    d,sgn = 1,1
    for j in range(len(a)-1):
        p = next((p for p in range(j,len(a)) if a[p][j]),None)
        if p is None:
            return 0
        if p!=j:
            a[p],a[j] = a[j],a[p]
            sgn = -sgn
        t = a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                m = t*a[i][k]-a[i][j]*a[j][k]
                assert m%d==0
                a[i][k] = m//d
        d = t
    return sgn*a[-1][-1]

def facets(G):
    out = set()
    for B in combinations(G,6):
        w = tuple((-1)**j*det([b[:j]+b[j+1:] for b in B]) for j in range(7))
        z = [sum(a*b for a,b in zip(w,g)) for g in G]
        if max(z)==0:
            z,w = [-i for i in z],tuple(-i for i in w)
        if min(z)>=0 and max(z)>0:
            d = reduce(gcd,w)
            out.add(tuple(i//d for i in w))
    return out

def lr(h,x):
    def part(h,x):
        return tuple(sum(d for d,t in zip(x,h) if i<t) for i in range(8))
    a,b,c = [part(h[s],x[s]) for s in (slice(3),slice(3,5),slice(5,7))]
    k,r = divmod(sum(a+b+c),8)
    assert r==0 and k>=c[0]
    v = tuple(k-z for z in reversed(c))
    assert all(l<=n for l,n in zip(a,v)) and sum(v)-sum(a)==sum(b)
    cells = [(i,j) for i in range(8) for j in reversed(range(a[i],v[i]))]
    idx = {c:t for t,c in enumerate(cells)}
    top = [idx.get((i-1,j),-1) for i,j in cells]
    right = [idx.get((i,j+1),-1) for i,j in cells]
    n = sum(z>0 for z in b)
    word,used = [0]*len(cells),[0]*n
    def visit(t):
        if t==len(cells):
            return 1
        lo = word[top[t]]+1 if top[t]>=0 else 0
        hi = word[right[t]] if right[t]>=0 else n-1
        ans = 0
        for z in range(lo,hi+1):
            if used[z]<b[z] and (z==0 or used[z]<used[z-1]):
                used[z]+=1
                word[t]=z
                ans+=visit(t+1)
                used[z]-=1
        return ans
    return visit(0)

Bpos = [(2,5),(3,5),(3,6)]
for p,q in [(0,0),(0,1),(0,2),(1,1)]:
    h = (2,4,6)+Bpos[p]+Bpos[q]
    rows = set(map(tuple,np.eye(7,dtype=int)))
    for I,J,K in horn[8]:
        sets = (I,J,tuple(7-i for i in K))
        w = tuple(8*sum(i<t for i in S)-len(I)*t
                  for S,H in zip(sets,(h[:3],h[3:5],h[5:])) for t in H)
        d = reduce(gcd,w)
        assert d>0
        rows.add(tuple(v//d for v in w))
    R = np.array(sorted(rows),dtype=np.int32)
    for side in (4,5,8):
        grid = np.indices((side,)*7,dtype=np.int32).reshape(7,-1).T
        X = grid[grid@h%8==0]
        for j in range(0,len(R),32):
            X = X[(X@R[j:j+32].T>=0).all(1)]
        weak = set(tuple(map(int,x)) for x in X)
        G = []
        for x in sorted(weak,key=lambda x:(sum(x),x)):
            if any(x) and not any(tuple(a-b for a,b in zip(x,g)) in weak for g in G):
                G.append(x)
        F = facets(G)
        bases = [(ix,abs(det(ix))) for ix in combinations(G,7)]
        bases = [(ix,D) for ix,D in bases if D]
        if bases and F and F<=rows:
            break
    else:
        raise ArithmeticError("could not certify generating cone")
    F = np.array(sorted(F),dtype=np.int32)
    assert (np.array(G)@R.T>=0).all()
    assert all(sum(a*b for a,b in zip(h,g))%8==0 for g in G)
    print("order",p,q,"side",side,"facets",len(F),"generators",G,flush=True)

    # In a seven-ray basis B of trace-lattice index m, m L is contained
    # in Z B. Thus EVERY trimmed coefficient belongs to {0,1/m,...,1}.
    # This avoids using any stored generator lists or coset representatives.
    indices = Counter()
    reps = set()
    cubes = {}
    for basis,D in bases:
        m,rem = divmod(D,8)
        assert not rem and 1<=m<=4
        indices[m]+=1
        if m not in cubes:
            cubes[m] = np.array(list(product(range(m+1),repeat=7)),dtype=np.int32)
        z = cubes[m]@np.array(basis,dtype=np.int32)
        y = z[(z%m==0).all(1)]//m
        y = y[(y@h%8==0) & (y@F.T>0).all(1)]
        reps.update(tuple(map(int,u)) for u in y)
    minima = []
    for x in sorted(reps,key=lambda x:(sum(x),x)):
        if not any((F@(np.array(x)-u)>=0).all() for u in minima):
            minima.append(x)
    print("order",p,q,"basis indices",sorted(indices.items()),"trimmed",len(reps),
          "global minimum : exact LR",[(x,lr(h,x)) for x in minima],flush=True)
```
