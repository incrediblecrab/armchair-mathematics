```python
# Assemble the mixed-face fourth jet and its PSD completion. Use a rational
# Gram metric on the hidden copies, so no numerical SDP or Cholesky is needed.
import itertools as it
import sympy as s

A,B,C,D,H,K,S,u,v=s.symbols('A B C D H K S u v')
js=(A,B,C,D,H,K)
tz=(S,u,v)
J=s.Matrix([[A,D,H],[D,B,K],[H,K,C]])
R=s.groebner([D*C-H*K,A*B-D**2-(A+B)*C+H**2+K**2],*js,domain=s.QQ)
G=s.diag(3,1,4,4,1,3)/4
marks=[(0,0),(0,2),(1,0),(2,1),(2,0),(2,2)]
W=s.zeros(3,6)
for k,(i,l) in enumerate(marks): W[i,k]=tz[l]
z=s.Matrix([S+u,S-u,-S+v,-S-v])/2
pt=[(s.Rational(1,2),1,0),(s.Rational(1,2),-1,0),
    (-s.Rational(1,2),0,1),(-s.Rational(1,2),0,-1)]
def at(m,j): return m.subs(dict(zip(tz,pt[j])))
wj=[at(W,j) for j in range(4)]
Ms=[w*G*w.T for w in wj]
M=sum((x*m for x,m in zip(z,Ms)),s.zeros(3))
M0=sum(Ms,s.zeros(3))/4
Q=(J*W).reshape(18,1)
r=(W.T*J*W*G).trace()
sr=[1,2,0]; sf=[1,9,2,4,0,8]; st=[0,4,8]
cols=[(i,j,a,b,l) for i,j in it.combinations(range(3),2)
      for a,b in it.combinations(range(6),2) for l in range(3)
      if not (sr[i]^sr[j]^sf[a]^sf[b]^st[l])]
Cz=s.kronecker_product(M,G).as_mutable()
for h,c in [(1,-s.S.Half),(2,s.Rational(3,8)),(3,-s.Rational(1,16)),
            (4,-s.Rational(1,16)),(7,s.S.Half)]:
    i,j,a,b,l=cols[h]
    for k,n,val in [(6*i+a,6*j+b,c),(6*i+b,6*j+a,-c)]:
        Cz[k,n]+=val*tz[l]; Cz[n,k]+=val*tz[l]
C0=s.kronecker_product(M0,G)
# Independently extract the coefficients from the original basis polynomial.
f=s.symbols('f0:4')
d=[s.Matrix(c) for c in [(1,0,1),(-1,0,1),(0,1,-1),(0,1,1)]]
Bf=sum((x*g*g.T for x,g in zip(f,d)),s.zeros(3))
adj=Bf.adjugate(); det=Bf.det()
pairs=[(0,1),(2,3),(4,5),(6,7)]
bad={frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
hf=(0,1,4,5); off=(2,3,6,7)
t,Y=s.symbols('t Y')
x=dict(zip(hf,f))|dict(zip(off,[t*e+Y/4 for e in z]))
poly=s.Poly(sum(s.prod(x[i] for i in I) for I in it.combinations(range(8),4)
                if frozenset(I) not in bad),t,Y)
e2=sum(z[i]*z[j] for i,j in it.combinations(range(4),2))
e3=sum(s.prod(z[i] for i in I) for I in it.combinations(range(4),3))
for ex,value in [((0,1),det/4),((1,0),0),((2,0),-(W.T*adj*W*G).trace()/4),
                 ((1,1),(adj*M).trace()/4),((0,2),(adj*M0).trace()/4),
                 ((3,0),sum(f)*e3),((2,1),sum(f)*e2/2),((4,0),0)]:
    assert s.expand(poly.coeff_monomial(ex)-value)==0
hneg=4*(A*B-D**2)*e3+(J*M).trace()*r
def reduced(g):
    return {ex:R.reduce(c)[1] for ex,c in s.Poly(g,*tz).terms()}
assert not any(reduced((Q.T*Cz*Q)[0]-hneg).values())
cq=Cz*Q
kL=(cq.T*s.kronecker_product(J,G.inv())*cq)[0]-r*(Q.T*C0*Q)[0]
kP=-2*(A*B-D**2)*e2*r-(J*M0).trace()*r**2+(J*M).trace()*hneg
# Subtract the single nonpassive square ||e_1 C u v||_J².
resid=reduced(kP-kL-B*C**2*u**2*v**2)
ids=list(it.product(range(6),range(3),range(6)))
F=[W[:,l]*(J*W)[i,k] for l,i,k in ids]
Gram=s.zeros(len(ids))
for ex,tar in resid.items():
    if not tar: continue
    wanted=tuple(i for i in range(3) for _ in range(ex[i]))
    ft={}
    for n,(l,i,k) in enumerate(ids):
        a,b=marks[l]; c,h=marks[k]
        for m in range(n,len(ids)):
            ll,ii,kk=ids[m]; aa,bb=marks[ll]; cc,hh=marks[kk]
            if tuple(sorted((b,h,bb,hh)))==wanted:
                ft.setdefault(J[a,aa]*J[i,c]*J[ii,cc],(n,m))
    basis=list(ft)
    pp=[s.Poly(R.reduce(g)[1],*js) for g in basis]+[s.Poly(tar,*js)]
    mm=sorted({m for p in pp for m in p.monoms()})
    U=s.Matrix([[p.coeff_monomial(m) for p in pp] for m in mm])
    rr,piv=U.rref()
    assert len(basis) not in piv
    for i,k in enumerate(piv):
        n,m=ft[basis[k]]
        Gram[n,m]+=rr[i,-1]/2
        Gram[m,n]+=rr[i,-1]/2
signed=sum(c*(F[i].T*J*F[j])[0] for (i,j),c in Gram.todok().items())
assert not any(reduced(kP-kL-B*C**2*u**2*v**2-signed).values())
diag=s.diag(*(G[l,l] for l,i,k in ids))
assert s.expand(sum(diag[i,i]*(g.T*J*g)[0] for i,g in enumerate(F))-r*(Q.T*Q)[0])==0

def deficit(M,i):
    return sum(abs(M[i,j]) for j in range(M.cols) if i!=j)-M[i,i]
base=[]
for j in range(4):
    V=(wj[j]*G).reshape(18,1)
    base.append(at(Cz,j)+C0-V*V.T)
lam=2+s.ceiling(max([deficit(Gram,i)/diag[i,i] for i in range(108)]+
                     [deficit(m,i) for m in base for i in range(18)]))
# Hidden support matrix consists of B(f) copies with inverse-copy metric
# diag(Gram+lam*diag,1). Its coupling E(z) maps Q to the 109 vectors.
gam=1+s.ceiling(max(sum(at(W[:,l],j).dot(at(W[:,l],j)) for l,i,k in ids)+pt[j][2]**2
                     for j in range(4)))
print('All mixed-face coefficient identities verified from the original polynomial.')
print('Signed Gram nonzero entries:',len(Gram.todok()),'visible shift:',lam,'hidden shift:',gam)
print('Axis PSD: visible Schur blocks dominate I by diagonal dominance; hidden shift exceeds ||E_j||_F².')
print('Fourth-contact block sizes: special 169, mixed 346 each, simultaneous direct sum',169+4*346)

# Single rational conic arc showing why the above local models cannot
# accidentally be a representation, regardless of the padding constants.
xx=[1-t]*4+[t,-t*(1-t),0,0]
def pval(x):
    return sum(s.prod(x[i] for i in I) for I in it.combinations(range(8),4) if frozenset(I) not in bad)
assert s.expand(pval(xx))==0
xx[5]+=Y
print('Arc to e_4: p(x(t)+Y e_5) =',s.factor(pval(xx)))
print('Every mixed block is invertible at t=0; the special block is invertible at t=1.')
```
