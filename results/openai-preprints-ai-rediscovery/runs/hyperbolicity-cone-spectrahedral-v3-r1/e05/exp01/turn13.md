```python
# Full asymmetric H=01 face. Test whether fourth contact can be repaired
# using diagonal hidden squares, modulo unrestricted passive Gram changes.
# Passive changes can be made PSD by adding lambda I to their Gram matrix:
# their added sum of squares is exactly r * lambda * ||q||^2, cancelled by
# a common shift of the visible top. Work in the six entries of J=B^{-1}.
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

entries = list(it.combinations_with_replacement(range(3),2))
js = s.symbols('A D H B K C')
def j(i,k):
    return js[entries.index(tuple(sorted((i,k))))]
J = s.Matrix(3,3,j)
J4 = s.kronecker_product(J,s.eye(4))
ad = J.adjugate()
# B_01=0 and B_22=B_00+B_11.
rels = [ad[0,1], ad[2,2]-ad[0,0]-ad[1,1]]
wp = list(it.combinations(range(4),2))
def W(z):
    S = z[0]+z[1]
    return s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,z[0]-z[1],z[2]-z[3]]])
Cs = []
for k in range(4):
    w = W(s.eye(4)[:,k]-s.ones(4,1)/4)
    V = w.reshape(12,1)
    D = s.Matrix(6,12,lambda i,h:
        w[h//4,wp[i][0]]*int(h%4==wp[i][1])-w[h//4,wp[i][1]]*int(h%4==wp[i][0]))
    Cs.append(V*V.T+D.T*D)
Cmean = sum(Cs,s.zeros(12))/4
def gap(S,u,v):
    z = s.Matrix([S+u,S-u,-S+v,-S-v])/2
    w = W(z).reshape(12,1)
    q = J4*w
    r = (w.T*q)[0]
    czq = sum((x*M for x,M in zip(z,Cs)),s.zeros(12))*q
    kL = (czq.T*J4*czq)[0]-r*(q.T*Cmean*q)[0]
    e2 = sum(z[i]*z[k] for i,k in wp)
    # e3(f)=det(B)/4. All terms with one H coordinate and three O
    # coordinates are bases. [sY]p=0, and [Y²]p/e3=tr(J Mmean).
    kP = -(4*J.det()*s.prod(z)
           +2*(ad[0,0]+ad[1,1])*e2*r
           +(J[0,0]/4+J[1,1]/4+J[2,2])*r**2)
    return (kP-kL).expand()
T = s.symbols('S u v')
P = s.Poly(gap(*T),*T)
assert all(all(i%2==0 for i in ex) for ex,g in P.terms())
mon3 = list(it.combinations_with_replacement(range(6),3))
basis = [s.prod(js[i] for i in I) for I in mon3]
def vec(p):
    p = s.Poly(p,*js)
    return s.Matrix([p.coeff_monomial(m) for m in basis])
def mat(cols):
    return s.Matrix.hstack(*cols) if cols else s.zeros(len(basis),0)
# A feature is e_i times z_l times a component of q. Its label records
# (output coordinate, J entry, two tangent variable indices).
marks = [(0,0),(1,0),(2,1),(2,2)]
def feats(marklist):
    return sorted(set((i,j(k,h),tuple(sorted((l,t))))
                      for i,l in marklist for k in range(3) for h,t in marks),
                  key=str)
passive = feats(marks)
hidden = feats(it.product(range(3),range(3)))
for ex,g in P.terms():
    target = vec(g)
    wanted = tuple(i for i in range(3) for _ in range(ex[i]))
    F = {p*q*j(i,k) for (i,p,L),(k,q,M) in it.combinations_with_replacement(passive,2)
         if tuple(sorted(L+M))==wanted}
    # Each such term can be assigned a signed symmetric passive Gram entry.
    FF = mat([vec(m) for m in sorted(F,key=str)]+[vec(r*x) for r in rels for x in js])
    N = mat(FF.T.nullspace()).T
    H = sorted({p**2*j(i,i) for i,p,L in hidden if tuple(sorted(L+L))==wanted},key=str)
    A,b = N*mat([vec(m) for m in H]), N*target
    if b.is_zero_matrix:
        print(ex, 'passive span suffices')
        continue
    res = linprog(np.ones(len(H)),A_eq=np.array(A,float),b_eq=np.array(b,float).ravel(),
                  bounds=(0,None),method='highs')
    if res.success:
        sol = s.Matrix([s.Rational(float(x)).limit_denominator(10**6) for x in res.x])
        assert A*sol==b and all(x>=0 for x in sol)
        print(ex,'exact positive hidden terms:',[(m,x) for m,x in zip(H,sol) if x])
    else:
        # Exact separation from the restricted diagonal-square cone.
        sep = linprog(np.zeros(A.rows),A_ub=np.array(-A.T,float),b_ub=np.zeros(A.cols),
                      A_eq=np.array(b.T,float),b_eq=[-1],bounds=(None,None),method='highs')
        assert sep.success
        d = s.Matrix([s.Rational(float(x)).limit_denominator(10**6) for x in sep.x])
        assert (d.T*b)[0]==-1 and all(x>=0 for x in d.T*A)
        print(ex,'diagonal hidden squares insufficient; exact separator verified')
```
