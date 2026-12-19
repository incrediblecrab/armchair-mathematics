```python
from fractions import Fraction as F
from itertools import accumulate
import sympy as sp

# Test the formal duals of ALL five realized dual-polar series. These
# are growing-term controls with more feasibility than a Leonard array:
# both sets of structure constants are nonnegative, and all valencies
# and multiplicities are integers (the primal ones interchanged).
# This does NOT assume that the formal dual is itself a graph.
#
# Original graph: maximal singular d-spaces, adjacent in codimension
# one, with field order Q and polar parameter s=Q**e. Its eigenvalues
# are theta_j=s*[d-j]_Q-[j]_Q in strictly decreasing order.
# In the formal dual with generator original E1, the candidate Q-first
# cosines at distance j are theta_j/k, NOT the original E1 cosines.
Q,s,Z=sp.symbols("Q s Z",positive=True)  # Z=Q**d
# Original shell generating polynomial: prod_{j<d}(1+s Q^j X).
# Dividing its values at Q^(-1),Q^(-2) by its value at 1 telescopes.
mT=(Q+s)/(Q+s*Z)
mT2=mT*(Q**2+s)/(Q**2+s*Z)
m1=sp.factor((1-mT)**2/(mT2-mT**2))
T=sp.symbols("T",positive=True)
U=sp.factor((T-mT)/(1-mT))  # T=Q**(-i)
lastgap=sp.factor(m1*(U.subs(T,Q/Z)-U.subs(T,1/Z)))
print("original m1:",m1)
print("formal dual eigenvalues at i=d-1 minus i=d:",lastgap)
assert sp.factor(lastgap-(Q**2+s*Z)*(Q+s*Z)/(Q*(Q+s)*Z))==0
# For p|Q, v_p(s)>=0 and d>=5. In the two numerator factors the
# smaller-valuation summands are Q² and Q, respectively. Therefore
# v_p(lastgap)=(2-d)*v_p(Q)-v_p(Q+s)<0. Both dual eigenvalues are
# rational, so an adjacency realization would make both integers.
print("rational spectrum integrality excludes EVERY formal dual above for d>=5")

def examine(Q,s,d):
    J=lambda j:(Q**j-1)//(Q-1)
    theta=[s*J(d-j)-J(j) for j in range(d+1)]
    H=[s*Q**(d-i)+Q**(i-1) for i in range(1,d+1)]
    assert H==[x-y for x,y in zip(theta,theta[1:])]
    g=[F(h,H[0]) for h in H]
    R=[F(i*i)/t for i,t in enumerate(accumulate(g),1)]
    n=d-2
    margin=n*n*H[n]-(2*n+1)*sum(H[:n])
    assert (margin>0)==(R[n-1]>R[n])
    assert all((a+c)==(Q+F(1,Q))*b for a,b,c in zip(g,g[1:],g[2:]))
    if margin>0:
        assert R[n-1]>max(R[-2:])
    return margin,R,g[1]

def check_Q_order(Q,s,d):
    J=lambda j:(Q**j-1)//(Q-1)
    eig=[s*J(d-j)-J(j) for j in range(d+1)]
    b=[s*Q**i*J(d-i) for i in range(d)]+[0]
    c=[J(i) for i in range(d+1)]
    k=b[0]
    shell=[1]
    for i in range(d):
        h,r=divmod(shell[-1]*b[i],c[i+1])
        assert r==0
        shell.append(h)
    U=[]
    for th in eig:
        row=[F(1),F(th,k)]
        for i in range(1,d):
            row.append(((th-k+b[i]+c[i])*row[i]-c[i]*row[-2])/b[i])
        assert (th-k+c[d])*row[d]==c[d]*row[-2]
        U.append(row)
    for j in range(d+1):
        path={h for h in range(d+1) if h!=j and
              sum(n*v*x*y for n,v,x,y in zip(shell,U[1],U[j],U[h]))}
        assert path=={h for h in (j-1,j+1) if 0<=h<=d}
    m=F(sum(shell))/sum(n*v*v for n,v in zip(shell,U[1]))
    dual_eig=[m*x for x in U[1]]
    assert all(x>y for x,y in zip(dual_eig,dual_eig[1:]))
    assert dual_eig[-2]-dual_eig[-1]==lastgap.subs(
        {globals()["Q"]:Q,globals()["s"]:s,Z:Q**d})
    return dual_eig[-2]-dual_eig[-1]

for Q0,s0,d0 in [(2,1,13),(2,2,7),(4,2,6),(4,8,5),(2,4,6)]:
    print("both first-idempotent identifications checked; Q,s,d,last spectral gap:",
          Q0,s0,d0,check_Q_order(Q0,s0,d0))

for Q0,s0 in [(2,1),(2,2),(2,4),(3,1),(3,3),(3,9),(4,2),(4,8)]:
    for d in range(5,501):
        margin,R,g2=examine(Q0,s0,d)
        if margin>0:
            print("formal dual Q,s:",Q0,s0,"first strict-hit diameter:",d,
                  "argmax:",R.index(max(R))+1,"integer margin:",margin)
            if (Q0,s0)==(2,2):
                print("  exact g2 and scores at d-2,d-1,d:",g2,*R[-3:])
            break
    else:
        print("no hit through d=500 for",Q0,s0)

# Uniform large-d behavior: after division by n² Q^(d-2), H_(d-1)
# contributes 1+s*Q^(3-d), whereas the subtracted term is O(1/n)
# since sum_{i<=n} H_i/Q^(d-2) is bounded independently of d.
# Thus every fixed Q,s eventually strictly beats both formal endpoints.
```
