```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import time
from functools import lru_cache, reduce
import numpy as np

# Remove an independent bag of size a and weighted degree d. If its
# complement satisfies S <= 2(n-a)/3, the two-block comparison gives
# S <= 2n/3 whenever d <= 4n/9, by the 2-by-2 determinant test.
# This cuts away part of weight space *before* any quadratic tests.
t = 8
E = list(it.combinations(range(t),2))
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)],dtype=np.int64)
def primitive(v):
    g = reduce(math.gcd,map(abs,v))
    return tuple(int(u)//g for u in v)

def deletion_certificate(B):
    k = len(B)
    triangles = [set(q) for q in it.combinations(range(k),3)
                 if all(B[i,j] for i,j in it.combinations(q,2))]
    for m in range(1<<k):
        U = {i for i in range(k) if m>>i&1}
        if all(not B[i,j] for i,j in it.combinations(U,2)) and all(U&q for q in triangles):
            return "independent + triangle-free"
    # The interlacing upper bound 18m-6m_H is monotone under deleting
    # edges, so the smallest-bag proof also covers spanning subgraphs
    # of the fixed seven-type core.
    for p in it.permutations(range(7)):
        if all(not B[i,j] or core[p[i],p[j]] for i,j in it.combinations(range(k),2)):
            return "subgraph of core"
    return None

def vertices(A,eligible):
    # Exact double description. Rays are primitive integer vectors in
    # homogeneous weight coordinates. Their tight facets label the edges.
    R = [tuple(int(i==j) for i in range(t)) for j in range(t)]
    active = [((1<<t)-1) ^ (1<<j) for j in range(t)]
    for j in eligible:
        h = tuple(map(int,9*A[j]-4))
        s = [sum(a*b for a,b in zip(h,r)) for r in R]
        new = {r:(a|(1<<(t+j)) if v==0 else a)
               for r,a,v in zip(R,active,s) if v>=0}
        for u in range(len(R)):
            if s[u]<=0: continue
            for v in range(len(R)):
                if s[v]>=0: continue
                f = active[u]&active[v]
                if any(k not in (u,v) and a&f==f for k,a in enumerate(active)):
                    continue
                ray = primitive(tuple(s[u]*b-s[v]*a for a,b in zip(R[u],R[v])))
                new[ray] = f | (1<<(t+j))
        R,active = list(new),list(new.values())
    return R,active

def run(mask):
    start = time.monotonic()
    A = np.zeros((t,t),dtype=np.int64)
    A[:7,:7] = core
    A[:7,7] = A[7,:7] = [(mask>>i)&1 for i in range(7)]
    cert = [deletion_certificate(np.delete(np.delete(A,i,axis=0),i,axis=1))
            for i in range(t)]
    eligible = [i for i in range(t) if cert[i]]
    R,active = vertices(A,eligible)
    print("mask, bag-deletion certificates, vertices of remaining polytope:",
          mask,cert,len(R),flush=True)
    if not R: return
    edges = [(i,j) for i,j in E if A[i,j]]
    forms = {}
    def add(M):
        g = reduce(math.gcd,map(int,abs(M).ravel()))
        if g:
            M = M//g
            forms.setdefault(M.tobytes(),M)
    def negform(x,d=64):
        v = np.sqrt(np.maximum(x,1e-10))
        l,U = np.linalg.eigh(v[:,None]*A*v)
        Z = np.rint(d*U*np.sqrt(np.maximum(-l,0))/v[:,None]).astype(np.int64)
        return 4*d**4-9*(d*d*A+Z@Z.T)**2
    for r in R:
        x = np.array(r)/sum(r)
        add(negform(x))
    xn = np.array(R,dtype=float)
    xn /= xn.sum(axis=1)[:,None]
    add(negform(xn.mean(axis=0)))
    # Exact color-interlacing and three-class Gram tests.
    assert any(all(c[i]!=c[j] for i,j in edges)
               for c in it.product(range(4),repeat=t))
    add(16-27*A)
    for c in it.product(range(4),repeat=t):
        labels = list(dict.fromkeys(i for i in c if i))
        if labels!=list(range(1,len(labels)+1)): continue
        if any(c[i] and c[i]==c[j] for i,j in edges): continue
        h = np.array(c)!=0
        K = np.outer(h,h)
        F = 4-9*A+3*A*K
        P = K*(6*np.equal.outer(c,c).astype(np.int64)-2)
        add(F)
        add(F-P)
        G = K*(3*np.equal.outer(c,c).astype(np.int64)-1)
        add(4-(3*A+G)**2)
    forms = np.stack(list(forms.values()))
    ra = np.array(R,dtype=np.int64)
    # Exact signs, computed in bounded batches to avoid a large tensor.
    bits = [[0]*len(R) for _ in R]
    for j in range(0,len(forms),128):
        f = forms[j:j+128]
        if int(np.abs(f).max())*max(map(sum,R))**2 >= 2**62:
            f = f.astype(object)
        K = (ra@f)@ra.T
        signs = np.packbits(K>=0,axis=0,bitorder="little")
        for a in range(len(R)):
            for b in range(a+1):
                bits[a][b] |= int.from_bytes(signs[:,a,b].tobytes(),"little")<<j
                bits[b][a] = bits[a][b]
    full = (1<<len(forms))-1
    def covered(face):
        h = full
        for i,a in enumerate(face):
            for b in face[:i+1]:
                h &= bits[a][b]
                if not h: return False
        return True
    whole = tuple(range(len(R)))
    if covered(whole):
        print("Entire remaining polytope certified by one quadratic form.",flush=True)
        return
    facets = [frozenset(i for i,a in enumerate(active) if a>>k&1)
              for k in range(2*t)]
    @lru_cache(None)
    def sides(face):
        s = frozenset(face)
        ff = {s&f for f in facets} - {s,frozenset()}
        return sorted(tuple(sorted(h)) for h in ff if not any(h<g for g in ff))
    # Pulling triangulation. Coning the facets not containing the apex
    # covers a polytope exactly; every subdivision likewise uses both cones.
    def simplices(face,dim):
        if len(face)==dim+1:
            yield face
        else:
            ss = sides(face)
            a = min(face,key=lambda i:sum(len(s) for s in ss if i not in s))
            for s in ss:
                if a not in s:
                    for part in simplices(s,dim-1):
                        yield (a,)+part
    def exact_K(V,F):
        cap = int(abs(F).max()) * max(sum(map(int,r)) for r in V)**2
        if cap>=2**62: V=V.astype(object)
        return (V@F)@V.T
    def adaptive(V,depth,budget):
        sizes = np.array([sum(map(int,r)) for r in V],dtype=float)
        W = V/sizes[:,None]
        f = negform(W.mean(axis=0))
        K = exact_K(V,f)
        if np.all(K>=0): return True
        if depth==12 or budget[0]==0: return False
        U = np.array(K,dtype=float)/np.outer(sizes,sizes)
        np.fill_diagonal(U,np.inf)
        i,j = np.unravel_index(np.argmin(U),U.shape)
        if U[i,j]>=0:
            i,j = np.unravel_index(np.argmax(((W[:,None,:]-W[None,:,:])**2).sum(2)),U.shape)
        # Split near the midpoint but keep primitive coordinates small.
        si,sj = int(sizes[i]),int(sizes[j])
        a,b = max(1,round(sj/min(si,sj))),max(1,round(si/min(si,sj)))
        r = primitive(tuple(a*int(x)+b*int(y) for x,y in zip(V[i],V[j])))
        B,C = V.copy(),V.copy()
        B[i],C[j] = r,r
        budget[0] -= 1
        return adaptive(B,depth+1,budget) and adaptive(C,depth+1,budget)
    direct = dynamic = unresolved = skipped = 0
    first = None
    for simplex in simplices(whole,7):
        if covered(simplex):
            direct+=1
        elif time.monotonic()-start>110:
            skipped+=1
        elif adaptive(ra[list(simplex)],0,[120]):
            dynamic+=1
        else:
            unresolved+=1
            if first is None: first=simplex
    print("mask, exact forms, simplices, direct, adaptive, unresolved, skipped:",
          mask,len(forms),direct+dynamic+unresolved+skipped,direct,dynamic,
          unresolved,skipped,flush=True)
    if first is not None:
        print("first unresolved simplex rays:",[R[i] for i in first],flush=True)

for mask in (19,27):
    run(mask)
```
