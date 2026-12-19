```python
from itertools import permutations, combinations
from collections import Counter
from math import gcd
from functools import reduce
from fractions import Fraction
import numpy as np
from sympy import Matrix, ilcm

# Independently rebuild the 33-orbit certificate, then look for a forced
# fractional count involving fewer orbits or a simple matching statistic.
raw = """0b1236485a79cdef 012b36485a79cdef 0123485a6b79cdef 0123456b798acdef
012345678a9bcdef 0123456789abcdef 012345678a9bcedf 012345678a9bcfde
012345678a9cbedf 012345687a9bcedf 0123456879abcedf 0123456879acbedf
012345687a9bcfde 012345687a9cbedf 012345687a9cbdef 0123465879acbedf
0123465879acbfde 012346587a9bcfde 012346587a9cbedf 012346587a9cbfde
012346587b9caedf 012346587c9abedf 012346587d9facbe 012346578d9facbe
012346578c9fadbe 01234b586e7d9fac 0123485b6e7d9fac 0123485a6e7d9fbc
0123485d6e7b9fac 0123485d6e7b9caf 0123485c6e7b9daf 0124385c6e7b9daf
012c3a46587d9fbe""".split()
w = np.array([14,6,3,10,15,15,4,18,14,4,21,13,2,24,6,6,12,10,24,7,4,3,0,22,23,12,22,10,22,3,1,0,0], dtype=np.int64)
H = np.empty((322560,16),np.uint8)
z = 0
for a,b,c,d in permutations(range(1,16),4):
    if c==a^b or d in (a^b,a^c,b^c,a^b^c): continue
    L=[0]
    for v in (a,b,c,d): L += [x^v for x in L]
    H[z:z+16]=np.arange(16,dtype=np.uint8)[:,None]^np.array(L,np.uint8)
    z+=16
assert z==len(H)
T=np.tile(np.arange(16,dtype=np.uint8),(120,1))
for r,(a,b) in enumerate(combinations(range(16),2)): T[r,a],T[r,b]=b,a
def edges(g):
    return [(int(g[2*i],16),int(g[2*i+1],16)) for i in range(8)]
def images(g,group):
    x,y=np.array(edges(g)).T
    a,b=group[:,x],group[:,y]
    codes=np.sort(16*np.minimum(a,b)+np.maximum(a,b),axis=1)
    result=np.zeros(len(group),np.uint64)
    for col in codes.T: result=(result<<np.uint64(8))|col
    return result
adj=np.array([images(g,T) for g in raw])
A=np.zeros((33,33),dtype=np.int64)
orbs=[]
for i,g in enumerate(raw):
    O=np.unique(images(g,H))
    ptr=np.minimum(np.searchsorted(O,adj),len(O)-1)
    A[i]=(O[ptr]==adj).sum(axis=1)
    orbs.append(O)
assert len(np.unique(np.concatenate(orbs)))==sum(map(len,orbs))==2027025
assert (A.sum(axis=0)==120).all()
q=np.array([16*len(o)//5 for o in orbs])
assert all(16*len(o)%5==0 for o in orbs)
assert np.array_equal(A@q,120*q)
assert (w@A%25==0).all() and int(w@q)%25==5
print("independent dual check: wA/25 =",list(map(int,w@A//25)),
      "wq =",int(w@q),flush=True)

M=Matrix(A.tolist())
N=Matrix.hstack(*M.nullspace())
print("rank",33-N.cols,"matching eigenvalues",M.eigenvals(),flush=True)
def primitive(v):
    den=int(ilcm(1,1,*[a.q for a in v]))
    a=[int(t*den) for t in v]
    d=reduce(gcd,a)
    return tuple(t//d for t in a)
def candidates(V,names):
    V=Matrix(V)
    R=V*N
    h=V*Matrix(q.tolist())
    for k in range(1,min(4,R.cols+1)+1):
        good=[]
        for supp in combinations(range(R.rows),k):
            B=R[list(supp),:]
            for t in B.T.nullspace():
                c=primitive(t)
                if not all(c): continue
                total=sum(x*int(h[i]) for x,i in zip(c,supp))
                if total%120==0: continue
                u=tuple(sum(x*int(V[i,j]) for i,x in zip(supp,c)) for j in range(33))
                good.append((sum(map(abs,c)),abs(total),[(names[i],x) for i,x in zip(supp,c)],str(Fraction(total,120)),u))
        if good:
            ans=min(good,key=lambda a:a[:2])
            print("small relation: terms",ans[2],"forced count",ans[3],flush=True)
            return ans[-1]
    return None

u=candidates(Matrix.eye(33),raw)
# Also test functions recognizable without a list of the H-orbits:
# relative alternating-cycle lengths against each of the 15 translations.
def partition(g,d):
    mate={}
    for x,y in edges(g): mate[x]=y; mate[y]=x
    left=set(range(16)); lens=[]
    while left:
        x=min(left); l=0
        while x in left:
            left.remove(x); left.remove(mate[x]); x=mate[x]^d; l+=1
        lens.append(l)
    return tuple(sorted(lens,reverse=True))
hist=[Counter(partition(g,d) for d in range(1,16)) for g in raw]
parts=sorted(set().union(*hist))
V=Matrix([[hh[p] for hh in hist] for p in parts])
v=candidates(V,parts)
# Provide exact numerical row-space certificate for the sparse orbit relation:
# z A = D u; then u y = z q / D regardless of binary constraints.
if u is not None:
    sol,params=M.T.gauss_jordan_solve(Matrix(u))
    sol=sol.subs(dict.fromkeys(params,0))
    D=int(ilcm(1,1,*[t.q for t in sol])); Z=(D*sol).T
    assert Z*M==D*Matrix([u])
    print("orbit relation exact verifier: D =",D,"Z =",list(Z),
          "Zq =",int((Z*Matrix(q.tolist()))[0]),flush=True)
```
