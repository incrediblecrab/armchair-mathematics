```python
import sympy as s

# Two components K_{a,a,a,a} and K_{b,b,b,b}. On the two component
# constants use the quotient in vertex-value coordinates (not orthonormal).
p = s.symbols("p", real=True)
q = 1-p
z = p*q
U = s.ones(2,1)*s.Matrix([[p,q]])
P = s.eye(2)-U
H = s.diag(3*p/4,3*q/4)  # A/n on this subspace
M = U-H
K = (H+4*P*M**2*P).applyfunc(s.factor)
# The remaining nonzero quotient modes distinguish parts of one component.
excess = s.factor(s.trace(K**2)
                  + 3*sum((-u/4+u**2/4)**2 for u in (p,q))
                  - s.Rational(9,16))
assert s.factor(excess - 3*z*(65*z-6)/16) == 0
print("family: density = 3(1-2z)/4; norm excess = 3z(65z-6)/16, z=p(1-p)")
print("p=6/7 excess:", excess.subs(p,s.Rational(6,7)))

def certify(w, component, part, bridge=None):
    n = sum(w)
    k = len(w)
    A = s.Matrix(k,k,lambda i,j: int(component[i]==component[j] and part[i]!=part[j]))
    if bridge:
        i,j = bridge
        assert w[i]==w[j]==1
        A[i,j]=A[j,i]=1
    W = s.diag(*w)
    Q = A*W
    U = s.ones(k,1)*s.Matrix([w])/n
    P = s.eye(k)-U
    H = Q/n
    M = U-H
    corrected = H+4*P*M**2*P
    norm = s.trace(corrected**2)
    density = (s.Matrix([w])*Q*s.ones(k,1))[0]/n**2
    print("bridge",bridge,"n",n,"density",density,
          "norm squared",norm,"excess",norm-s.Rational(9,16))
    poly = Q.charpoly().as_poly()
    print("quotient charpoly",s.factor(poly.as_expr()),"additional zeros",n-k)
    roots = poly.intervals(eps=s.Rational(1,10**9))
    assert sum(m for _,m in roots)==k
    assert all(hi<=0 or lo>0 for (lo,hi),m in roots)
    pos = [(lo,hi,m) for (lo,hi),m in roots if lo>0]
    pos = [(s.floor(lo*10**5)/10**5,s.ceiling(hi*10**5)/10**5,m)
           for lo,hi,m in pos]
    D0 = s.Rational(9,16)*n*n
    print("positive root isolators with multiplicities",pos,
          "D interval",(D0-sum(m*hi**2 for lo,hi,m in pos),
                        D0-sum(m*lo**2 for lo,hi,m in pos)))

certify([6]*4+[1]*4, [0]*4+[1]*4, [0,1,2,3]*2)
# Also check whether the failure survives connecting the components by one edge.
certify([1,5,6,6,6,1,1,1,1], [0]*5+[1]*4, [0,0,1,2,3,0,1,2,3], (0,5))
```
