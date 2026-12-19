```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from math import isqrt, lcm
import time, hashlib
import numpy as np
from pysat.solvers import Solver

# Try to certify whole KZ shape boxes at once. Instead of quaternion
# subdivisions, split on the physical coordinate signs of the 26 images.
# Every closed orthant fixes the support vector attaining each l1 norm.
# For support vectors s,t with k=s.t, and p.q=z, orthogonal Procrustes
# and AM-GM (first rescale p,q to equal lengths) give
#   2 (s.p)(t.q) <= 3 |p||q| + kz + sqrt((9-k^2)(|p|^2|q|^2-z^2)).
# This permits a DIRECT leaf conditional only on a Hamming distance.
# Gram-valid unit-pair hulls give additional leaves. SAT is a tree-search
# diagnostic here: do not call its UNSAT result an independent replay.
L=[v for v in product((-1,0,1),repeat=3) if v>(0,0,0)]
L += [tuple(-x for x in v) for v in L]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def ceilroot(n):
    z=isqrt(n)
    return z+(z*z<n)

rules=set()
for i in range(13):
    ms=[j for j in range(26) if dot(L[i],L[j])==1]
    for m in combinations(ms,3):
        if dot(L[m[0]],cross(L[m[1]],L[m[2]])):
            rules.update([((i,),m),(m,(i,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)):continue
    ms=[j for j in range(26) if all(dot(L[i],L[j])==1 for i in p)]
    rules.update((p,m) for m in combinations(ms,2))
rules=sorted(rules)
def gram_tests(P,M):
    if len(P)==len(M)==2:
        for side,grp in enumerate((P,M)):
            u,v=(L[k] for k in grp)
            yield side,u,sub(u,v)
            yield side,v,sub(v,u)
    else:
        side=int(len(M)==1)
        n=L[(P,M)[side][0]]
        A=[L[k] for k in (M,P)[side]]
        d=dot(A[0],cross(A[1],A[2]))
        assert d and all(dot(L[i],L[j])==1 for i in P for j in M)
        for i in range(3):
            c=cross(A[i-2],A[i-1])
            yield side,n,tuple(t if d>0 else -t for t in c)
tests=[list(gram_tests(*r)) for r in rules]
V=sorted(set(L)|{v for row in tests for side,n,d in row for v in (n,d)})
G=sorted(set(t for row in tests for t in row))
ix=np.array([[G.index(t) for t in row]+[len(G)]*(4-len(row)) for row in tests])
gi=[np.array([(i,V.index(n),V.index(d)) for i,(s,n,d) in enumerate(G) if s==side]).T for side in range(2)]
vs=np.array(V,dtype=np.int64)
idx=[V.index(t) for t in L[:13]]
scale=4096

def shape_bounds(box,W):
    assert 0<W<=2**16
    a,b,c,r,s=np.array(list(product(*box)),dtype=np.int64).T[:,:,None]
    n,m,k=vs.T[:,None,:]
    u=W*m-a*n
    parts=[((W*n+a*m+b*k,W),(r*(W*m+c*k),W*W),(s*k,W)),
           ((n,1),(u,r),(W*W*k-W*b*n-c*u,W*s))]
    bounds=[]
    for group in parts:
        l=np.stack([(scale*x//y).min(0) for x,y in group],1)
        h=np.stack([-((-scale*x)//y).min(0) for x,y in group],1)
        bounds.append((l,h))
    return bounds

cnf=[];num=78
def new():
    global num
    num+=1
    return num
def sign(side,i,k):
    t=1+39*side+3*(i%13)+k
    return t if i<13 else -t
def neq(a,b):
    v=new()
    cnf.extend([[-a,-b,-v],[a,b,-v],[-a,b,v],[a,-b,v]])
    return v
def iff_and(lits):
    v=new()
    cnf.extend([[-v,x] for x in lits])
    cnf.append([v]+[-x for x in lits])
    return v

# A physical row is a real linear functional on the labels. If two
# positive literals sum to a third label it cannot have negative sign.
# To include zero values coherently, perturb the functional infinitesimally
# before choosing its signs. The original vectors belong to those CLOSED
# orthants; actual zero components never shorten the resulting cover.
for side in range(2):
    for i,j in combinations(range(26),2):
        t=tuple(a+b for a,b in zip(L[i],L[j]))
        if t not in L: continue
        z=L.index(t)
        for k in range(3):
            cnf.append([-sign(side,i,k),-sign(side,j,k),sign(side,z,k)])
for k in range(3): cnf.append([sign(0,L.index((1,0,0)),k)])

dist={}
Dguard={}
for i,j in product(range(13),repeat=2):
    x=[neq(sign(0,i,k),sign(1,j,k)) for k in range(3)]
    dist[i,j]=x
    z=dot(L[i],L[j])
    for h in range(4):
        g=Dguard[i,j,h]=new()
        for bits in product((0,1),repeat=3):
            if sum(bits)!=h:continue
            forbid=[-a if b else a for a,b in zip(x,bits)]
            cnf.append([-g]+forbid)
            if (h==3 and z>0) or (h==0 and z<0):cnf.append(forbid)

@lru_cache(None)
def same(side,i,j):
    return iff_and([-neq(sign(side,i,k),sign(side,j,k)) for k in range(3)])
Hguard=[]
for P,M in rules:
    g=new();Hguard.append(g)
    cond=[same(s,min(t[0],j),max(t[0],j)) for s,t in enumerate((P,M)) for j in t[1:]]
    cnf.append([-g]+[-v for v in cond])

E=scale**2
def can_direct(j,z,k):
    # j is an upper bound on |p|^2 |q|^2 times E^2.
    return (3*ceilroot(j)+k*z*E+
            ceilroot((9-k*k)*max(0,j-z*z*E*E)))<=6*E
W=576
ends=[[0,72,144,216,288],list(range(-288,289,72)),[0,72,144,216,288],
      [495,504,540,576,612,648],[432,468,504,540,560]]
boxes=list(product(*(list(zip(e,e[1:])) for e in ends)))
def predicates(box,W):
    a,b,c,r,s=box
    if s[1]**2*W**2<r[0]**2*(W**2-c[1]**2):return None
    B=shape_bounds(box,W)
    norms=[(np.maximum(-l[idx],h[idx])**2).sum(1).tolist() for l,h in B]
    if min(norms[0])<E:return None
    flags=np.ones(len(G)+1,dtype=bool)
    for (l,h),(ii,u,v) in zip(B,gi):
        lo=np.minimum(np.minimum(l[u]*l[v],l[u]*h[v]),np.minimum(h[u]*l[v],h[u]*h[v]))
        flags[ii]=lo.sum(1)>=0
    hull=[Hguard[q] for q in np.flatnonzero(flags[ix].all(1))]
    groups=[]
    for i,j in product(range(13),repeat=2):
        z=dot(L[i],L[j]);n=norms[0][i]*norms[1][j]
        groups.extend(Dguard[i,j,h] for h in range(4) if can_direct(n,z,3-2*h))
    return groups,hull

def certificate(box,W,sol):
    p=predicates(box,W)
    if p is None:return "KZ",None
    d,h=p
    if not sol.solve(assumptions=d+h):
        return "all orientations UNSAT",tuple(sorted(sol.get_core() or []))
    return "sign gap",None

def exact_midpoint(box,W,q):
    # Explicit rational lattice in an unresolved shape; apply rational
    # orientation q and enumerate both actual minima after clearing.
    a,b,c,r,s=[F(l+h,2*W) for l,h in box]
    w,x,y,z=q
    R=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
       (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
       (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
    T=((1,0,0),(a,r,0),(b,r*c,s))
    cols=[tuple(F(dot(row,t),dot(q,q)) for row in R) for t in T]
    den=lcm(*(x.denominator for col in cols for x in col))
    B=[tuple(int(t*den) for t in col) for col in cols]
    C=[cross(B[i-2],B[i-1]) for i in range(3)]
    det=dot(B[0],C[0]);assert det>0
    def sv(A,U):
        b=[min(sum(map(abs,v)) for v in A)*max(map(abs,t))//det for t in U]
        return min((sum(abs(dot(n,r)) for r in zip(*A)),n)
                   for n in product(*(range(-i,i+1) for i in b)) if n>(0,0,0)),b
    (p,n),pb=sv(B,C);(q,m),qb=sv(C,B)
    return F(p*q,det),(B,det,p,q,n,m,pb,qb)

print("Sign-CNF variables and clauses:",num,len(cnf),"KZ shape roots:",len(boxes),flush=True)
start=time.monotonic();counts=Counter();examples={};sizes=[];best=(F(0),None)
# Use an ordering coprime to 2560 so a time-limited run samples the root
# without duplicating one box. Closed endpoints are used throughout.
with Solver(name="g4",bootstrap_with=cnf) as sol:
    for it in range(len(boxes)):
        j=(1597*it+2559)%len(boxes)
        label,core=certificate(boxes[j],W,sol)
        counts[label]+=1
        if core is not None:sizes.append(len(core))
        if label not in examples:
            examples[label]=(j,boxes[j],core)
        if label=="sign gap" and counts[label]<=64:
            for quat in [(64,-12,19,26),(64,0,0,0),(64,9,-20,26)]:
                val,obj=exact_midpoint(boxes[j],W,quat)
                if val>best[0]:best=(val,(j,quat,obj))
        if it%128==127 and time.monotonic()-start>175:break
print("Whole-shape diagnostic:",dict(counts),"out of",it+1,"distinct roots.")
for k,(j,b,c) in examples.items():
    print("Example",k,"root",j,"endpoints / 576",b,"predicate core",c)
if sizes:print("UNSAT core sizes min/median/max:",min(sizes),sorted(sizes)[len(sizes)//2],max(sizes))
if best[1]:print("Highest EXACT gap probe:",best)
print("A satisfiable abstract sign assignment need not be a realizable rotation. Only an independently checked clause proof plus its geometric predicates would close an UNSAT box.")
```
