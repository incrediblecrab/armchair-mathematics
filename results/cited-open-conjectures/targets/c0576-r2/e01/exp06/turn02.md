```python
from itertools import combinations, product, islice
from collections import Counter
import sympy as sp
import numpy as np

# Canonical binary labels 0,...,7, with cycle adjacency modulo 8.
n, k, A, C = 8, 3, 60, 10
E = tuple(range(n))
lines = list(combinations(E, 2))
planes = [h for h in combinations(E, 4) if h[0]^h[1]^h[2]^h[3] == 0]
def edge(i,j): return int((i-j)%n in (1,n-1))
def kind(h): return sum(edge(i,j) for i,j in combinations(h,2))
K = sorted({kind(h) for h in planes})
P = [sum(kind(h)==z for h in planes) for z in K]
def sig(i,j):
    return tuple(sum(i in h and j in h and kind(h)==z for h in planes) for z in K)
rows = Counter((edge(i,j),sig(i,j)) for i,j in lines)
assert all(sum(s)==k for _,s in rows)

# The affine cycle symmetries x -> x+2 mod 8 and x -> 7-x are transitive.
# Check preservation of the actual plane set, rather than assuming unit
# rotations are affine. This justifies uniform empty-flag weights and a
# single point representative, but not averaging directions at that point.
for g in (lambda x:(x+2)%8,lambda x:7-x):
    assert {tuple(sorted(map(g,h))) for h in planes}==set(planes)
    assert all(edge(i,j)==edge(g(i),g(j)) for i,j in lines)
assert {(2*t+s)%8 for t in range(4) for s in (0,7)}==set(E)

# [empty,H] = fractional vertex cover of the cycle edges inside H;
# the induced subgraph is bipartite, so its optimum is its matching number.
# [i,H] requires p_H >= sum_{j in H\i} b_ij.
local = []
for z in K:
    floor = 0
    for h in planes:
        if kind(h)!=z: continue
        ed = [set(l) for l in combinations(h,2) if edge(*l)]
        matching = 2 if any(l.isdisjoint(v) for l,v in combinations(ed,2)) else int(bool(ed))
        floor = max(floor,matching,max(sum(i in l for l in ed) for i in h))
    local.append(floor)

# [0,E]: put w_j=c*edge(0,j)+s_j. Minimize sum s_j, s_j>=0,
# subject to the seven triple cover constraints. Enumerate all vertices
# of the dual packing polytope exactly by support and tight constraints.
H0=[h for h in planes if 0 in h]
M=sp.Matrix([[int(i in h) for h in H0] for i in E[1:]])
vertices={(1,(0,)*len(H0))}
for z in range(1,8):
    for J in combinations(range(7),z):
        for I in combinations(range(7),z):
            B=M.extract(I,J)
            if not B.det(): continue
            x=B.inv()*sp.ones(z,1)
            if min(x)<0: continue
            if max(M.extract(range(7),J)*x)>1: continue
            d=int(sp.ilcm(1,*[v.q for v in x]))
            y=[0]*7
            for j,v in zip(J,x): y[j]=int(d*v)
            vertices.add((d,tuple(y)))
cuts=set()
for d,y in vertices:
    s=tuple(sum(v for h,v in zip(H0,y) if kind(h)==z) for z in K)
    f=2*d-sum(v*sum(edge(0,j) for j in h if j) for h,v in zip(H0,y))
    cuts.add((d,s,f))
print("cycle plane edge counts, multiplicities, local floors:",K,P,local)
print("line incidence signatures:",sorted(rows.items()))
print("point dual vertices, projected cuts:",len(vertices),len(cuts))

def B2(x): return x*(x-1)//2
def B3(x): return x*(x-1)*(x-2)//6
def dot(s,p): return sum(v*p[:,i] for i,v in enumerate(s) if v) if any(s) else 0
cnt=Counter()
mins={}
def note(key,mask,q,v,a,c,p):
    ix=np.flatnonzero(mask)
    if not len(ix): return
    i=ix[q[ix].argmin()]
    val=(int(q[i]),int(a),int(c),tuple(map(int,p[i])),int(v[i]))
    if key not in mins or val<mins[key]: mins[key]=val

for c in range(C+1):
    it=product(*(range(f*c,4*A//n+1) for f in local))
    while batch:=list(islice(it,8192)):
        p=np.array(batch,dtype=np.int64)
        low=np.maximum(n*c//2, (n//4)*p.max(axis=1))
        for (e,s) in rows:
            low=np.maximum(low,dot(s,p)-(k-1)*e*c)
        for d,s,f in cuts:
            low=np.maximum(low,(dot(s,p)+f*c+d-1)//d)
        keep=low<=A
        if not keep.any(): continue
        p,low=p[keep],low[keep]
        edgeinc=sum(mult*dot(s,p) for (e,s),mult in rows.items() if e)
        cv=dot(P,p**3)+n*2*(k-1)*c**3-3*c*c*edgeinc
        cq=dot(P,B3(p))+(n*(2*k-3)-edgeinc)*B2(c)+n*2*(k-1)*B3(c)
        for a in range(int(low.min()),A+1):
            v=a**3-3*n*c*c*a-cv
            q=B3(a-1)-a*n*B2(c)-cq
            good=(low<=a)&(v>0)
            cnt["big_nef"]+=int(good.sum())
            cnt["negative"]+=int((good&(q<0)).sum())
            cnt["zero"]+=int((good&(q==0)).sum())
            note("all",good,q,v,a,c,p)
            if a<(n-1)*c:
                cnt["tree_excluded_lift"]+=int(good.sum())
                note("tree_excluded",good,q,v,a,c,p)
                if c>=2: note("tree_excluded_nonunit",good,q,v,a,c,p)
            if a==6 and c==1:
                ix=np.flatnonzero((p==2).all(axis=1))
                if len(ix):
                    i=ix[0]
                    print("cycle seed (nef threshold,V,Q):",low[i],v[i],q[i])
print("exact cycle box: c<=10, a<=60, every feasible integral plane parameter:",dict(cnt))
print("minimizers (Q,a,c,p in edge-count order,V):",mins)
```
