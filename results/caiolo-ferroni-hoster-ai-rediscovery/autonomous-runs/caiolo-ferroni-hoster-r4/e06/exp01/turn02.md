```python
from math import comb, gcd
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
n = 9
E = sorted({tuple(sorted(e)) for e in
            [(i,(i+1)%n) for i in range(n)] +
            [(0,2),(1,n//2),(2,n-2),(0,n//2+1)]})
q = len(E)
top = (1 << n)-1
I = [tuple(i for i,(a,b) in enumerate(E) if u>>a&1 and u>>b&1)
     for u in range(top+1)]

# Univariate coefficient basis: 1, s=1_{m>=2}, h=max(m-2,0).
# Both m=1+s+h and the tree-component validity indicator are exact in this basis.
# Arrays below store mixed coefficients, not evaluations on a truncated search grid.
def components(u):
    block = [1 << i for i in range(n) if u >> i & 1]
    for e in I[u]:
        a,b = E[e]
        A = next(x for x in block if x >> a & 1)
        B = next(x for x in block if x >> b & 1)
        if A != B:
            block.remove(A)
            block.remove(B)
            block.append(A|B)
    return block

cc = [components(u) for u in range(top+1)]
mf = [u.bit_count()-len(cc[u]) for u in range(top+1)]
possible = [all(c.bit_count()>1 for c in cc[u]) for u in range(top+1)]
treecomps = [[tuple(I[u].index(i) for i in I[c]) for c in cc[u]
              if len(I[c]) == c.bit_count()-1] for u in range(top+1)]

def isforest(mask):
    parent = list(range(n))
    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a
    while mask:
        bit = mask & -mask
        a,b = E[bit.bit_length()-1]
        a,b = root(a),root(b)
        if a == b:
            return False
        parent[a] = b
        mask ^= bit
    return True

forest_ok = np.array([isforest(i) for i in range(1 << q)])
card = np.array([i.bit_count() for i in range(1 << q)])
@lru_cache(None)
def forest_table(u):
    ids = I[u]
    masks = np.array([0], dtype=np.int64)
    for i in ids:
        masks = (masks[:,None] + np.array([0,1 << i])).ravel()
    f = np.zeros((2,)*len(ids)+(mf[u]+1,), dtype=np.int64)
    idx = np.flatnonzero(forest_ok[masks])
    f.reshape(len(masks),-1)[idx,card[masks[idx]]] = 1
    # Coefficient for mixed support S is the number of forests containing S;
    # either nonconstant basis element has coefficient 1 in m.
    for j in range(len(ids)):
        v = f.swapaxes(0,j)
        v[0] += v[1]
    return f.reshape(len(masks),-1)

@lru_cache(None)
def gapmat(r,s,dual):
    gap = r-s
    i = gap-int(dual)
    mat = np.zeros((s//2+1,(r-int(dual))//2+1),dtype=np.int64)
    for a in range(mat.shape[0]):
        for j in range(i//2+1):
            mat[a,a+j] = (-1)**(gap+1+j)*comb(i-j,j)
    return mat

def project_valid(out,u):
    # For each simple-tree component J multiply by 1-prod_{e in J}(1-s_e).
    # Multiplication by (1-s) kills s,h and maps 1 to 1-s.
    for J in treecomps[u]:
        assert J
        sl = [slice(None)]*out.ndim
        for e in J:
            sl[e] = 0
        base = out[tuple(sl)].copy()
        for b in product((0,1), repeat=len(J)):
            for e,h in zip(J,b):
                sl[e] = h
            if sum(b)%2:
                out[tuple(sl)] += base
            else:
                out[tuple(sl)] -= base

def build():
    A = [None]*(top+1)
    for u in range(top+1):
        if not possible[u]:
            continue
        dual = u == top
        a = u.bit_count()
        iu = I[u]
        A[u] = []
        splits = []
        if u:
            w = (u-1)&u
            while True:
                if possible[w]:
                    D = u^w
                    iw,id_ = I[w],I[D]
                    order = iw + id_
                    axes = tuple(order.index(i) for i in iu if i in order)+(len(order),)
                    sl = tuple(slice(None) if i in order else 0 for i in iu)
                    splits.append((w,D,len(iw),len(id_),axes,sl))
                if not w:
                    break
                w = (w-1)&u
        for k in range(mf[top^u]+1):
            r = a+k
            L = (r-int(dual))//2+1
            out = np.zeros((3,)*len(iu)+(L,),dtype=np.int64)
            if r == 0:
                out[0] = 1
            for j in range(k):
                out += comb(k,j)*(A[u][j] @ gapmat(r,a+j,dual))
            for w,D,nw,nd,axes,sl in splits:
                f = forest_table(D)
                b = w.bit_count()
                v = np.zeros((3**nw,2**nd,L),dtype=np.int64)
                for e in range(f.shape[1]):
                    B = 0
                    for j in range(k+1):
                        z = A[w][e+j].reshape(3**nw,-1)
                        B = B + comb(k,j)*(z @ gapmat(r,b+e+j,dual))
                    v += B[:,None,:]*f[None,:,e,None]
                v = v.reshape((3,)*nw+(2,)*nd+(L,))
                for j in range(nw,nw+nd):
                    v = np.take(v,(0,1,1),axis=j)
                out[sl] += v.transpose(axes)
                del v
            project_valid(out,u)
            A[u].append(out)
    return A[top][0]

G = build()
# Change basis to the exact orthant data:
# trit 0 fixes m=1, trit 1 evaluates m=2, trit 2 takes f(3)-f(2).
# Within a fixed strong-edge set the reconstructed polynomial is multiaffine in m-2.
for j in range(q):
    v = G.swapaxes(0,j)
    v[1] += v[0]
# Modular int64 operations above are exact after decoding: each final coefficient
# is a signed sum of <=2^q gamma entries, each <= the maximal flags <=(3q)^n.
bound = (1 << q)*(3*q)**n
assert bound < 1 << 63
sample = (1,2,1,2,1,2,1,2,2,2,2,1,1)
assert tuple(G[tuple(x-1 for x in sample)]) == (14889,3825099,60180408,130385966,23270416)
print("edges",E,"mixed terms",3**q,"integer bound",bound,"seconds",round(monotonic()-start,2))

d = (n-1)//2
rows = G.reshape(-1,d+1)
nonzero = np.any(rows != 0,axis=1)
print("nonzero orthant coefficients",int(nonzero.sum()),"max absolute entry",int(np.abs(rows).max()))
base = G[(slice(0,2),)*q].reshape(-1,d+1)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        g = reduce(gcd,a,0)
        a = [v//g for v in a]
    return a

def sturm(row):
    P = primitive(list(map(int,row)))
    seq = [P,primitive([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a) >= len(b):
            j = len(a)-len(b)
            c = a[-1]*(1 if b[-1] > 0 else -1)
            a = [abs(b[-1])*x for x in a]
            for i,y in enumerate(b):
                a[i+j] -= c*y
            a = primitive(a)
        seq.append([-v for v in a])
    seq.pop()
    if len(seq[-1]) > 1:
        t = sp.Symbol("t")
        Q = sp.Poly.from_list(P[::-1],t).sqf_part()
        return sturm(Q.all_coeffs()[::-1])
    def variations(xs):
        a = [v>0 for v in xs if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    return len(P)-1,variations([s[-1]*(-1)**(len(s)-1) for s in seq]),variations([s[0] for s in seq])

counts = Counter(sturm(row) for row in base)
print("all binary base points: (sqf degree,V(-inf),V(0))",dict(counts))
# For all unbounded multiplicities, test common separating signs on every
# coefficient of every orthant. The empty shifted monomial must be strict.
def signed_eval(rows,a,b,sign):
    weights = [sign*a**i*b**(d-i) for i in range(d+1)]
    if int(np.max(np.abs(rows)))*sum(map(abs,weights)) >= 1 << 63:
        return rows.astype(object) @ weights
    return rows @ np.array(weights,dtype=np.int64)

forms = [(1,0,1),(-1,1,-1),(-1,4,1),(-1,32,-1),(0,1,1)]
cert = True
for a,b,sgn in forms:
    values = signed_eval(rows,a,b,sgn)
    basevalues = signed_eval(base,a,b,sgn)
    neg = int(np.count_nonzero(values < 0))
    strictmin = int(basevalues.min())
    cert &= not neg and strictmin > 0
    print("form", (a,b,sgn),"min(nonzero polynomials)",int(values[nonzero].min()),
          "min(base points)",strictmin,"negative terms",neg)
    if neg:
        idx = int(np.argmin(values))
        print("worst trits",tuple(map(int,np.unravel_index(idx,(3,)*q))),
              "Gterm",tuple(map(int,rows[idx])))
print("all multiplicities certified",bool(cert),"seconds",round(monotonic()-start,2))
```
