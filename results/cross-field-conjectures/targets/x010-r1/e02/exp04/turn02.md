```python
import sympy as S
import numpy as np
from itertools import combinations
from scipy.optimize import linprog
from scipy.linalg import qr

R = S.Rational
r = R(47,15)
a,b,c,d = R(437,430),R(117,215),R(11,10),R(13,60)
u = S.symbols("u", real=True)
H,L = a+b*u, -c+d*u
xH,xL = -R(37,39),-R(3,26)
val = lambda f,z: f.subs(u,z)
X = [(z,val(f,z)) for z,f in [(xH,H),(R(47,26),H),(xL,L),(R(38,39),L)]]
p = [R(j,325) for j in (144,36,64,81)]
k = R(423,85)
J = {(i,j):p[i]*p[j]*(k*(1+X[i][0]*X[j][0]+X[i][1]*X[j][1])
                        -X[i][0]*X[j][0]-r*X[i][1]*X[j][1])
     for i,j in combinations(range(4),2)}
assert min(J.values())>=0 and sum(p)==1
for i in range(4):
    for g,rate in enumerate((1,r)):
        assert sum(J[tuple(sorted((i,j)))]*(X[i][g]-X[j][g])
                   for j in range(4) if j!=i)==p[i]*rate*X[i][g]
assert all(sum(p[i]*X[i][g]**2 for i in range(4))==1 for g in (0,1))
print("off-dictionary competitor X,p,J:",X,p,J,flush=True)

# P=conv{X[0],X[2],(qL,l(qL)),(qH,h(qH))}; independently qH,qL>=2000
# whenever these are the two rail edges. Bound only equality contacts.
cap=(8*c+a)/(4*d-b)
tanL=r*c/((r-1)*d)
assert cap<31 and a*c==1+b*d
points=[]
for name,f,m,left,right,mother,kother in [
        ("H",H,b,xH,S.Integer(31),d,-c),("L",L,d,xL,tanL,b,a)]:
    # A moving hub on the same rail contributes only its own abscissa and tangency.
    # An opposite moving hub at q contributes q*D+F.
    D=mother*u-r*f
    Dends=[val(D,z) for z in (left,right)]
    fixed_bound=max(abs(left),abs(right))*(
        (r-1)*max(abs(val(f,z)) for z in (left,right))+abs(kother))
    assert Dends[0]*Dends[1]>0 and min(map(abs,Dends))>1 and fixed_bound<2000
    print(name,"moving cross-rail coefficient endpoints",Dends,"fixed |term| <=",fixed_bound)
    roots={left,S.Integer(0)}
    for poly in [f,r*f-m*u]+[(r-1)*u*f-r*hu*f+u*hv for hu,hv in (X[0],X[2])]:
        roots.update(z for z in S.solve(poly,u) if z.is_real and left<=z<=right)
    points.extend((z,val(f,z)) for z in sorted(roots,key=float))
print("retained rail dictionary:",list(enumerate(points)),flush=True)

n=len(points)
edges=list(combinations(range(n),2))
E=S.zeros(1+2*n,n+len(edges))
C=S.zeros(E.cols,1)
rhs=S.eye(E.rows)[:,0]
for i,(s,v) in enumerate(points):
    E[0,i]=1
    E[1+2*i,i]=-s
    E[2+2*i,i]=-r*v
    C[i]=s*s
for z,(i,j) in enumerate(edges,n):
    for g in range(2):
        delta=points[i][g]-points[j][g]
        E[1+2*i+g,z]=delta
        E[1+2*j+g,z]=-delta
fl=lambda M: np.asarray(M.evalf(),dtype=float)
Ef=fl(E)
res=linprog(-fl(C).ravel(),A_eq=Ef,b_eq=fl(rhs).ravel(),bounds=(0,None),method="highs-ds")
assert res.success,res.message
print("LP scout max A:",-res.fun,flush=True)

# Recover and check a primal/dual certificate in the exact quadratic field.
simp=lambda z:S.factor(S.expand(z))
def square_solve(M,y):
    return (M.inv(method="DM")*y).applyfunc(simp)
pos=np.flatnonzero(res.x>1e-8).tolist()
rr=qr(Ef[:,pos].T,pivoting=True)[2][:len(pos)].tolist()
w=square_solve(E.extract(rr,pos),rhs.extract(rr,[0]))
assert (E[:,pos]*w-rhs).applyfunc(simp)==S.zeros(E.rows,1)
assert all(z>0 for z in w)
A=simp((C.extract(pos,[0]).T*w)[0])
labels=[("p",i) for i in range(n)]+[("J",ij) for ij in edges]
print("exact primal max-A candidate:",A,[(labels[i],str(z)) for i,z in zip(pos,w)],flush=True)

yf=-res.eqlin.marginals
tight=np.flatnonzero(abs(Ef.T@yf-fl(C).ravel())<1e-7).tolist()
rank=np.linalg.matrix_rank(Ef[:,tight])
idx=[tight[i] for i in qr(Ef[:,tight],pivoting=True)[2][:rank]]
M=E[:,idx].T
y=C.extract(idx,[0])
for j in range(E.rows):
    if M.rows==E.rows: break
    ej=S.eye(E.rows)[j,:]
    test=M.col_join(ej)
    if np.linalg.matrix_rank(fl(test))>M.rows:
        M=test
        y=y.col_join(S.Matrix([R(float(yf[j])).limit_denominator(10**7)]))
dual=square_solve(M,y)
slacks=(E.T*dual-C).applyfunc(simp)
assert all(z>=0 for z in slacks) and simp(dual[0]-A)==0
print("verified exact optimum",A,"sign(max A - 1)",S.sign(A-1))
print("dual C and site vectors:",dual[0],
      [(str(dual[1+2*i]),str(dual[2+2*i])) for i in range(n)])
if A>=1:
    print("mix max-A design with vertical-axis pair; max-A design weight",simp(1/A))
```
