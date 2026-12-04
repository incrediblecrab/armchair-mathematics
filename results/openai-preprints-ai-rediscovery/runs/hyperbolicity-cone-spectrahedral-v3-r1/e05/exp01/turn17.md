```python
# Mixed face: allow each hidden uv-square to mix range coordinates and
# J entries. Work modulo the *exact* passive span and face relations.
import itertools as it
import sympy as s
import numpy as np
from scipy.optimize import linprog

A,B,C,D,H,K=s.symbols('A B C D H K')
js=(A,B,C,D,H,K)
J=s.Matrix([[A,D,H],[D,B,K],[H,K,C]])
R=s.groebner([D*C-H*K,A*B-D**2-(A+B)*C+H**2+K**2],*js,domain=s.QQ)
mons=list(it.combinations_with_replacement(range(6),3))
def vec(g):
    g=s.Poly(R.reduce(g)[1],*js)
    return s.Matrix([g.coeff_monomial(s.prod(js[i] for i in m)) for m in mons])
cache={}
def entry(i,k,p,q):
    mon=J[i,k]*p*q
    if mon not in cache: cache[mon]=vec(mon)
    return cache[mon]

# Output row and tangent index of each W column. Every q entry is
# J[range,row] times that single tangent variable.
marks=[(0,0),(0,2),(1,0),(2,1),(2,0),(2,2)]
ids=list(it.product(range(6),range(3),range(6)))
def feat(idx):
    l,i,k=idx
    h,t=marks[k]
    j,r=marks[l]
    return j,J[i,h],tuple(sorted((t,r)))
passive={}
for I,idx in enumerate(ids):
    i,p,L=feat(idx)
    for K0 in range(I,len(ids)):
        k,q,N=feat(ids[K0])
        if tuple(sorted(L+N))==(1,1,2,2):
            passive.setdefault(J[i,k]*p*q,(I,K0))
pcols=sorted(passive,key=str)
P=s.Matrix.hstack(*(vec(m) for m in pcols))
pv=P.rref()[1]
P=P[:,pv]
labels=[passive[pcols[i]] for i in pv]
target=(3*A**2*C+47*A*C**2-3*A*H**2-36*A*K**2+
        64*B*C**2-47*C*H**2-64*C*K**2+36*D*H*K)/64
g=vec(target)
N=s.Matrix.hstack(*P.T.nullspace()).T
# Each atom e_i p uv is available from a genuine E(z)q:
# select q_{k,col} with tangent u and multiply by v or vice versa.
ps=sorted({J[k,h] for h,t in marks if t in (1,2) for k in range(3)},key=str)
atoms=list(it.product(range(3),ps))
cand=[((i,1),) for i in range(len(atoms))]
cand+= [((i,1),(j,sgn)) for i,j in it.combinations(range(len(atoms)),2)
        for sgn in (1,-1)]
def square(terms):
    out=s.zeros(len(mons),1)
    for l,a in terms:
        i,p=atoms[l]
        for m,b in terms:
            k,q=atoms[m]
            out+=a*b*entry(i,k,p,q)
    return out
Hid=s.Matrix.hstack(*(square(t) for t in cand))
T=N*Hid
rows=list(T.T.rref()[1])
M,bb=T[rows,:],(N*g)[rows,:]
sol=linprog(np.ones(len(cand)),A_eq=np.array(M,float),b_eq=np.array(bb,float).ravel(),
            bounds=(0,None),method='highs')
print('uv mixed-square LP:',sol.message,'passive rank',P.cols,'quotient test rank',M.rows)
if sol.success:
    coeff=s.Matrix([s.Rational(float(x)).limit_denominator(10**7) for x in sol.x])
    assert T*coeff==N*g and all(x>=0 for x in coeff)
    out=P.gauss_jordan_solve(g-Hid*coeff)[0]
    assert P*out+Hid*coeff==g
    print('Exact positive hidden squares (weight, terms (row,J entry,multiplier)):',
          [(x,[(*atoms[l],a) for l,a in cand[j]]) for j,x in enumerate(coeff) if x])
    print('Signed passive terms (W-column,q-row,q-column on each side):',
          [(x,ids[i],ids[j]) for x,(i,j) in zip(out,labels) if x])
    print('Size bound for mixed block:',19+3*(sum(bool(x) for x in coeff)+108))
else:
    sep=linprog(np.zeros(M.rows),A_ub=np.array(-M.T,float),b_ub=np.zeros(M.cols),
                A_eq=np.array(bb.T,float),b_eq=[-1],bounds=(None,None),method='highs')
    if sep.success:
        d=s.Matrix([s.Rational(float(x)).limit_denominator(10**7) for x in sep.x])
        assert (d.T*bb)[0]==-1 and all(x>=0 for x in d.T*M)
        mat=s.Matrix(len(atoms),len(atoms),
                     lambda l,m:(d.T*(N*entry(atoms[l][0],atoms[m][0],
                                                atoms[l][1],atoms[m][1]))[rows,:])[0])
        print('Exact separator; PSD on arbitrary uv squares?',mat.is_positive_semidefinite)
```
