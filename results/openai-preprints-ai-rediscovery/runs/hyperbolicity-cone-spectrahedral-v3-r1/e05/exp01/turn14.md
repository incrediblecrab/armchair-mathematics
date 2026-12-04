```python
# Full asymmetric H=(0,1,2,3): use mixed hidden squares for the u²v²
# coefficient that the diagonal-square separator ruled out in turn 13.
import itertools as it
import sympy as s

A,B,C,D,H,K,S,u,v = s.symbols('A B C D H K S u v')
J = s.Matrix([[A,D,H],[D,B,K],[H,K,C]])
R = s.groebner([D*C-H*K, A*B-D**2-(A+B)*C+H**2+K**2],
               A,B,C,D,H,K,domain=s.QQ)
def equal_mod_face(a,b):
    return all(R.reduce(x)[1]==0 for x in s.Poly(a-b,S,u,v).coeffs())
def W(z):
    h = z[0]+z[1]
    return s.Matrix([[h,0,0,0],[0,h,0,0],[0,0,z[0]-z[1],z[2]-z[3]]])
z = s.Matrix([S+u,S-u,-S+v,-S-v])/2
w = W(z)
q = J*w
wp = list(it.combinations(range(4),2))
Cs = []
for k in range(4):
    wj = W(s.eye(4)[:,k]-s.ones(4,1)/4)
    V = wj.reshape(12,1)
    E = s.Matrix(6,12,lambda i,h:
        wj[h//4,wp[i][0]]*int(h%4==wp[i][1])-wj[h//4,wp[i][1]]*int(h%4==wp[i][0]))
    Cs.append(V*V.T+E.T*E)
Q = q.reshape(12,1)
r = (w.T*q).trace()
cq = sum((x*M for x,M in zip(z,Cs)),s.zeros(12))*Q
kL = (cq.T*s.kronecker_product(J,s.eye(4))*cq)[0]-r*(Q.T*sum(Cs,s.zeros(12))*Q)[0]/4
X = (A+B)*C-H**2-K**2
e2 = sum(z[i]*z[j] for i,j in wp)
kP = -4*J.det()*s.prod(z)-2*X*e2*r-((A+B)/4+C)*r**2
gap = (-J.det()*S**4+C*(A*B-D**2)*S**2*(u**2+v**2)
       +(4*C*X-J.det())*u**2*v**2)/4
assert equal_mod_face(kP-kL,gap)
print("Compact fourth gap: 4g = -det(J) S^4 + C(AB-D^2) S^2(u^2+v^2)"
      " + (4CX-det(J)) u^2v^2, X=(A+B)C-H^2-K^2.")

# All four vectors are linear in the tangent variables times linear in q.
# In particular, they are valid range-to-hidden couplings E(z)q, not
# abstract squares whose features would have to depend on f.
def dot(a,b):
    return (a.T*J*b)[0]
eye = s.eye(3)
hidden = [
    (1,eye[:,2]*S*q[1,1]),
    (3,v*(eye[:,0]*q[2,2]-eye[:,2]*q[0,2])),
    (3,v*(eye[:,1]*q[2,2]-eye[:,2]*q[1,2])),
    (1,v*(eye[:,0]*q[1,2]-eye[:,1]*q[0,2]))]
hsq = sum(c*dot(h,h) for c,h in hidden)/4

# The signed remainder uses only passive features W_l q_ik. Record their
# constant Gram matrix, so its PSD completion is checked explicitly.
ids = list(it.product(range(4),range(3),range(4)))
F = [w[:,l]*q[i,k] for l,i,k in ids]
G = s.zeros(len(ids))
def term(c,a,b):
    i,j = ids.index(a),ids.index(b)
    G[i,j] += s.Rational(c,8)
    G[j,i] += s.Rational(c,8)
term(-1,(0,1,1),(0,1,1))
term(1,(1,0,1),(1,0,1))
term(1,(0,2,1),(0,2,1))
term(-1,(1,2,1),(1,2,1))
term(-1,(0,2,0),(1,2,1))
for l in [2,3]:
    term(1,(l,0,0),(l,1,1))
    term(-1,(l,0,1),(l,0,1))
signed = sum(x*dot(F[i],F[j]) for i,j,x in G.todok().items())
assert equal_mod_face(gap,hsq+signed)
assert all(1+G[i,i]>sum(abs(G[i,j]) for j in range(48) if j!=i) for i in range(48))
assert s.expand(sum(dot(h,h) for h in F)-r*(Q.T*Q)[0])==0
print("Exact certificate: 4 positive hidden squares plus 48 passive features;"
      " I+G is positive definite by strict diagonal dominance.")
print("A common +I visible mean cancels the 48 added diagonal squares."
      " The original axis Schur blocks were wedge Grams, hence +I makes"
      " them positive definite. A sufficiently large common hidden mean"
      " makes all off-face axes positive definite without changing order 4.")
print("Size",13+3*(4+48),": fourth contact at every positive f in H and every tangent z;"
      " no assertion of global cone equality.")
```
