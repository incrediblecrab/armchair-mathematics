```python
# Move to the mixed circuit H=(0,1,4,5). Find an equivariant cubic
# correction in pair coordinates and determine precisely which fourth
# coefficients cannot be repaired using signed passive features alone.
import itertools as it
import sympy as s

A,B,C,D,H,K,S,u,v=s.symbols('A B C D H K S u v')
js=(A,B,C,D,H,K)
J=s.Matrix([[A,D,H],[D,B,K],[H,K,C]])
R=s.groebner([D*C-H*K,A*B-D**2-(A+B)*C+H**2+K**2],*js,domain=s.QQ)
G=s.diag(3,1,4,4,1,3)/4
zz=(S,u,v)
z=s.Matrix([S+u,S-u,-S+v,-S-v])/2
W=s.Matrix([[S,v,0,0,0,0],[0,0,S,0,0,0],[0,0,0,u,S,v]])
q=J*W
def tr(m): return m.trace()
def minor(m,i,j,a,b): return m[i,a]*m[j,b]-m[i,b]*m[j,a]
point=[(s.Rational(1,2),1,0),(s.Rational(1,2),-1,0),(-s.Rational(1,2),0,1),(-s.Rational(1,2),0,-1)]
wj=[W.subs(dict(zip(zz,x))) for x in point]
Ms=[w*G*w.T for w in wj]
M=sum((x*m for x,m in zip(z,Ms)),s.zeros(3))
M0=sum(Ms,s.zeros(3))/4
r=tr(W.T*J*W*G)
e3=sum(s.prod(z[i] for i in I) for I in it.combinations(range(4),3))
e2=sum(z[i]*z[j] for i,j in it.combinations(range(4),2))
adj22=A*B-D**2
cubic=4*adj22*e3+tr(J*M)*r
# Enforce equivariance under both supported-pair swaps and both off-pair
# swaps. For a skew-times-skew term the four character bits must cancel.
sr=[1,2,0]; sf=[1,9,2,4,0,8]; st=[0,4,8]
cols=[(i,j,a,b,l) for i,j in it.combinations(range(3),2)
      for a,b in it.combinations(range(6),2) for l in range(3)
      if not (sr[i]^sr[j]^sf[a]^sf[b]^st[l])]
def reduced(g):
    return {ex:R.reduce(c)[1] for ex,c in s.Poly(g,*zz).terms()}
def coeff(g):
    return {(*ex,*m):n for ex,p in reduced(g).items() for m,n in s.Poly(p,*js).terms() if n}
fs=[coeff(2*zz[l]*minor(q,i,j,a,b)) for i,j,a,b,l in cols]
tar=coeff(cubic-tr(q.T*M*q*G))
keys=sorted(set(tar).union(*map(set,fs)))
mat=s.Matrix([[f.get(k,0) for f in fs]+[tar.get(k,0)] for k in keys])
rr,piv=mat.rref()
assert len(cols) not in piv
cs=s.zeros(len(cols),1)
for i,j in enumerate(piv): cs[j]=rr[i,-1]
print('equivariant cubic slopes: unknowns',len(cols),'rank',len(piv),
      'nonzero solution',[(j,x) for j,x in enumerate(cs) if x])
Cz=s.kronecker_product(M,G).as_mutable()
for (i,j,a,b,l),c in zip(cols,cs):
    for k,h,val in [(6*i+a,6*j+b,c),(6*i+b,6*j+a,-c)]:
        Cz[k,h]+=val*zz[l]; Cz[h,k]+=val*zz[l]
Q=q.reshape(18,1)
assert not coeff((Q.T*Cz*Q)[0]-cubic)
# The mean top is provisionally scalar-tensor; mean-axis positivity can
# later be restored using passive completion.
cq=Cz*Q
kL=(cq.T*s.kronecker_product(J,G.inv())*cq)[0]-r*tr(q.T*M0*q*G)
kP=-2*adj22*e2*r-tr(J*M0)*r**2+tr(J*M)*cubic
gs=reduced(kP-kL)
marks=[(i,l) for i in range(3) for l in range(3) if any(W[i,k].coeff(zz[l]) for k in range(6))]
Qmarks=sorted({(J[i,k],l) for i in range(3) for k,l in marks},key=str)
passive=sorted({(i,p,tuple(sorted((l,t)))) for i,l in marks for p,t in Qmarks},key=str)
for ex,g in gs.items():
    if not g: continue
    wanted=tuple(i for i in range(3) for _ in range(ex[i]))
    polys={R.reduce(p*q*J[i,k])[1] for (i,p,L),(k,q,N) in
           it.combinations_with_replacement(passive,2) if tuple(sorted(L+N))==wanted}
    bs=sorted({m for f in [*polys,g] for m,_ in s.Poly(f,*js).terms()})
    def vec(f):
        f=s.Poly(f,*js); return s.Matrix([f.coeff_monomial(m) for m in bs])
    Mpass=s.Matrix.hstack(*(vec(p) for p in sorted(polys,key=str)),vec(g))
    rr,piv=Mpass.rref()
    print(ex,'passive span suffices:',Mpass.cols-1 not in piv,'gap:',s.factor(g))
```

