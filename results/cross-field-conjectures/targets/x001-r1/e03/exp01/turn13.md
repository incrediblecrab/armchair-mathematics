```python
import itertools as it
import math
from fractions import Fraction as F

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

# Seek a short certificate for the exact local optimum, including when both
# CHSH equalities are broken. Work with the effective rows w_i = W^T u_i.
S = [(1,) + s for s in it.product((-1, 1), repeat=4)]
rays = set()
for shape in [(0,0,0,1,1), (0,1,1,1,1), (1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(v for v in h if v) > 0:
                rays.add(h)
R = sorted(rays)
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
A = [[abs(dot(s,h)) for s in S] for h in R]
pairs = [(0,1),(2,3)]
chi = [[s[i]*s[j] for s in S] for i,j in pairs]
U = [(F(1),F(0)),(F(0),F(1)),(F(4,5),F(3,5)),
     (F(4,5),F(-3,5)),(F(5,13),F(12,13))]
w = [(F(4,5)*x,F(3,5)*y) for x,y in U]
assert all(dot(u,u)==1 for u in U)
def b2(h,ww):
    return sum(sum(k*u[d] for k,u in zip(h,ww))**2 for d in (0,1))
sq = [b2(h,w) for h in R]
locked = [h for h in R if tuple(i for i,v in enumerate(h) if v) in pairs]
others = [i for i,h in enumerate(R) if h not in locked]
assert len(others)==136
mom = [dot(w[i],w[j]) for i,j in pairs]
assert mom == [0,F(7,25)]

# Write B_e=(b_plus+b_minus)/2, m_e=(b_plus-b_minus)/2, B=max_e B_e,
# where e ranges over just the two designated pairs. If each effective row
# moves by at most eps, B and either m_e change by at most 2 eps.
# From a central distribution p construct an UNNORMALIZED dual measure
# p'_s=p_s+[(B-1)+sum_e (m'_e-m_e) chi_e(s)]/16.
# Its mass is exactly B and the four locked rays are dominated, since
# B +/- m'_e >= B_e +/- m'_e. For other rays the required reserve is T_h*eps.
T = [sum(map(abs,h)) + F(sum(a)+sum(abs(dot(a,c)) for c in chi),8)
     for h,a in zip(R,A)]
def ceil(q):
    return -((-q.numerator)//q.denominator)
def ceil_root_plus(v,a):
    # Least integer z >= sqrt(v)+a, without evaluating the radical.
    z = math.isqrt(v.numerator//v.denominator)+math.floor(a)
    while z < a or (z-a)**2 < v:
        z += 1
    return z

def short_certificate():
    for radius in map(lambda d:F(1,d),(512,1024,2048,4096,8192)):
        for K in (50,100,150,200,300,400,800,1600,3200):
            eq = [[1]*16,*chi]
            targets = [K,*(int(K*v) for v in mom)]
            need = [ceil_root_plus(K*K*sq[i],K*radius*T[i]) for i in others]
            lower = ceil(F(6,16)*K*radius)
            res = milp(np.zeros(16),integrality=np.ones(16),
                       bounds=Bounds(np.full(16,lower),np.full(16,K)),
                       constraints=[LinearConstraint(eq,targets,targets),
                                    LinearConstraint([A[i] for i in others],need,np.inf)],
                       options={"time_limit":2.0})
            if res.x is None:
                continue
            N = [round(float(v)) for v in res.x]
            if [dot(a,N) for a in eq]!=targets or min(N)<lower:
                continue
            lhs = [F(dot(A[i],N),K)-radius*T[i] for i in others]
            if any(y<0 or y*y<sq[i] for y,i in zip(lhs,others)):
                continue
            for i,h in enumerate(R):
                if h in locked:
                    assert F(dot(A[i],N),K)**2 == sq[i]
            return radius,K,N,min(y*y-sq[i] for y,i in zip(lhs,others))
    raise ArithmeticError("no short certificate at attempted resolutions")

r,K,N,minsq = short_certificate()
print("EXACT TWO-PAIR OPTIMUM on closed effective-row radius",r)
print("center effective rows",w,"K",K,"sign counts",N)
print("minimum probability reserve after correction",F(min(N),K)-6*r/16,
      "minimum retained squared slack after full reserve",minsq)
print("If each ||w'_i-w_i|| <= radius, the full 140-ray optimum is exactly",
      "max_{(i,j)=(0,1),(2,3)} (||w'_i+w'_j||+||w'_i-w'_j||)/2.")
print("For strict interior perturbations every maximizing lambda is a convex combination",
      "of the maximizing designated CHSH pairs, with weights 1/2 on their +/- rays:",
      "all other rays have strict slack, all sign masses are positive, and a constant",
      "classical sign score forces the two +/- coefficients of each pair to be equal.")

# Verify switching of the active pair at genuine off-equality configurations.
def rotate(u,q):
    c,d=(1-q*q)/(1+q*q),2*q/(1+q*q)
    return (c*u[0]-d*u[1],d*u[0]+c*u[1])
def bracket(x,Q):
    f=math.isqrt(x.numerator*Q*Q//x.denominator)
    return F(f,Q),F(f+1,Q)
for k0,k2 in [(1,100),(100,1)]:
    rows=U.copy()
    rows[0],rows[2]=rotate(U[0],k0*r/400),rotate(U[2],k2*r/400)
    ww=[(F(4,5)*x,F(3,5)*y) for x,y in rows]
    assert all(sum((u[d]-v[d])**2 for d in (0,1))<r*r for u,v in zip(w,ww))
    br=[]
    for i,j in pairs:
        sqs=[sum((ww[i][d]+s*ww[j][d])**2 for d in (0,1)) for s in (1,-1)]
        bds=[bracket(x,1<<100) for x in sqs]
        br.append(tuple((bds[0][d]+bds[1][d])/2 for d in (0,1)))
    winner=0 if br[0][0]>br[1][1] else 1
    assert br[winner][0]>br[1-winner][1] and br[winner][1]<1
    print("rotation half-angle tangents (row 0,row 2)",k0*r/400,k2*r/400,
          "unique maximizing pair",pairs[winner],"exact deficit bracket",
          str(1-br[winner][1]),str(1-br[winner][0]))

# An original-definition equality at the paired center, using both blocks.
M=np.array([[int(k==i)+sg*int(k==j) for i,j in pairs for sg in (1,-1)]
            for k in range(5)],dtype=object)
V=np.array([U[2],U[3],U[0],U[1]],dtype=object)
H=np.array(U,dtype=object).T@M@V
bc=[sum(abs(dot(s,col)) for col in M.T) for s in S]
assert len(set(bc))==1 and bc[0]==4 and sum(v*v for v in H.flat)==16
print("center equality: M columns e0 +/- e1, e2 +/- e3; Bob rows",V.tolist(),
      "H",H.tolist(),"Frobenius squared",sum(v*v for v in H.flat),
      "classical scores across all 16 Alice signs",bc)
```
