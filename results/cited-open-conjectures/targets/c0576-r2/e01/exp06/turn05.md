```python
from itertools import combinations, product
from collections import Counter
from math import lcm, prod
import numpy as np
import sympy as sp

# Joint search: both edge weights act on the SAME divisor. Plane weights
# are independent for each joint (Hamming direction triple, cycle count).
n, k, A = 8, 3, 20
X = range(n)
L = list(combinations(X, 2))
H = [h for h in combinations(X, 4) if h[0]^h[1]^h[2]^h[3] == 0]
def edge(i,j): return int((i-j)%8 in (1,7))
def key(h):
    return (tuple(sorted((h[0]^j).bit_count() for j in h[1:])),
            sum(edge(i,j) for i,j in combinations(h,2)))
T = sorted(set(map(key,H)))
P = np.array([sum(key(h)==t for h in H) for t in T])
spaces = [tuple(sorted(h[0]^j for j in h[1:])) for h in H]
dirs = []
for t in T:
    s = {d for d,h in zip(spaces,H) if key(h)==t}
    assert len(s)==1
    dirs.append(s.pop())
assert len(T)==7 and all(P==2)
M = np.array([[int(d in s) for s in dirs] for d in range(1,8)])
assert all(M.sum(axis=1)==k)
print("Joint plane types in parameter order:", T, flush=True)

# The common translation subgroup preserves the actual cycle and partitions
# points into two orbits. Do not equate weights between those orbits.
G = {0,3,4,7}
O = [G, set(X)-G]
for g in G:
    assert all(edge(i^g,j^g)==edge(i,j) for i,j in L)
    assert all(key(tuple(sorted(i^g for i in h)))==key(h) for h in H)
rep = [min(o) for o in O]
inside = [[T.index(key(h)) for h in H if set(h)<=o] for o in O]
mixed = [T.index(key(h)) for h in H if len(set(h)&G)==2]
assert all(len(set(h)&G) in (0,2,4) for h in H)

# Exact dual vertices for [i,E] after subtracting the individual lower
# bounds b_ij. In XOR-direction coordinates both point orbits have M.
MS = sp.Matrix(M.tolist())
Y = {(1,(0,)*7)}
for z in range(1,8):
    for J in combinations(range(7),z):
        MJ = MS[:,list(J)]
        for R in combinations(range(7),z):
            B = MJ[list(R),:]
            if not B.det(): continue
            x = B.inv()*sp.ones(z,1)
            if min(x)<0 or max(MJ*x)>1: continue
            d = lcm(*(int(v.q) for v in x))
            y = [0]*7
            for j,v in zip(J,x): y[j]=int(d*v)
            Y.add((d,tuple(y)))
Y = sorted((d,y) for d,y in Y if not any((d,y)!=(f,z) and
           all(v*f<=u*d for v,u in zip(y,z)) for f,z in Y))
den = np.array([d for d,y in Y])
num = np.array([y for d,y in Y]).T.copy()
def B2(x): return x*(x-1)//2
def B3(x): return x*(x-1)*(x-2)//6

def tree_bound(bs):
    par = list(X)
    def root(x):
        while x!=par[x]: x=par[x]
        return x
    v=0
    for (i,j),w in sorted(zip(L,bs),key=lambda p:-p[1]):
        i,j=root(i),root(j)
        if i!=j: par[i]=j; v+=w
    return int(v)

def local(h,b):
    # Bottom-to-plane weighted fractional matching dual on K4:
    # its nonzero vertices are matchings or a half-integral triangle.
    # Point-to-plane intervals give the four weighted star bounds.
    i,j,s,t=h
    return max(b(i,j)+b(s,t),b(i,s)+b(j,t),b(i,t)+b(j,s),
               max((b(i,j)+b(i,s)+b(j,s)+1)//2 for i,j,s in combinations(h,3)),
               max(sum(b(i,j) for j in h if j!=i) for i in h))

counts=Counter()
mins={}
def note(label,good,q,a,c,h,p,v):
    ids=np.flatnonzero(good)
    if len(ids):
        i=ids[q[ids].argmin()]
        r=(int(q[i]),int(a),c,h,tuple(map(int,p[i])),int(v[i]))
        if label not in mins or r<mins[label]: mins[label]=r

for c in range(1,4):
    for h in product(range(4),repeat=3):
        if len(set(h))==1: continue
        def b(i,j): return c*edge(i,j)+h[(i^j).bit_count()-1]
        bs=np.array([b(i,j) for i,j in L])
        top=min(A,tree_bound(bs)-1)
        floor=np.array([max(local(f,b) for f in H if key(f)==t) for t in T])
        rad=top//2-floor+1  # two disjoint translates of every plane type
        if min(rad)<=0: continue
        lines=[bs[[i^j==d for i,j in L]] for d in range(1,8)]
        minb=np.array([v.min() for v in lines])
        sb2=np.array([(v*v).sum() for v in lines])
        bin2=np.array([B2(v).sum() for v in lines])
        lq=int(bin2.sum())
        # For empty-flag orbit weights u,v all constraints reduce to
        # lower bounds on 4u, 4v, and 4(u+v)=a.
        within=[max(2*b(i,j) for i,j in L if {i,j}<=o) for o in O]
        cross=max(4*b(i,j) for i,j in L if (i in G)!=(j in G))
        incpt=np.array([[b(i,i^d) for d in range(1,8)] for i in rep])
        offset=(incpt.sum(axis=1)[:,None]*den-(incpt@M)@num).max(axis=0)
        size=prod(map(int,rad))
        for start in range(0,size,4096):
            ix=np.arange(start,min(start+4096,size),dtype=np.int64)
            p=np.empty((len(ix),7),dtype=np.int64)
            for j in range(7):
                p[:,j]=floor[j]+ix%rad[j]; ix=ix//rad[j]
            inc=p@M.T
            low=np.maximum(cross,2*p[:,mixed].max(axis=1))
            low=np.maximum(low,sum(np.maximum(w,p[:,jj].max(axis=1)) for w,jj in zip(within,inside)))
            low=np.maximum(low,(inc-(k-1)*minb).max(axis=1))
            keep=low<=top
            if not keep.any(): continue
            p,inc,low=p[keep],inc[keep],low[keep]
            low=np.maximum(low,((p@num+offset+den-1)//den).max(axis=1))
            keep=low<=top
            if not keep.any(): continue
            p,inc,low=p[keep],inc[keep],low[keep]
            cv=(p**3)@P+2*(k-1)*sum(bs**3)-3*(inc@sb2)
            cq=B3(p)@P+(2*k-3)*lq-inc@bin2+2*(k-1)*sum(B3(bs))
            split=np.ones(len(p),dtype=bool)
            for col in (0,1):
                split &= np.logical_or.reduce([p[:,i]!=p[:,j] for i,j in combinations(range(7),2)
                                                if T[i][col]==T[j][col]])
            for a in range(int(low.min()),top+1):
                v=a**3-3*a*int(sb2.sum())-cv
                q=B3(a-1)-a*lq-cq
                good=(low<=a)&(v>0)
                counts["big_nef_tree_excluded"]+=int(good.sum())
                counts["plane_parameters_require_both_types"]+=int((good&split).sum())
                counts["negative"]+=int((good&(q<0)).sum())
                counts["zero"]+=int((good&(q==0)).sum())
                note("all",good,q,a,c,h,p,v)
                note("both_plane_types_indispensable",good&split,q,a,c,h,p,v)
                if c>=2: note("both_indispensable_c>=2",good&split,q,a,c,h,p,v)
    print("through c =",c,dict(counts),flush=True)
print("exact minima (Q,a,c,Hamming weights,joint plane weights,V):",mins)
```
