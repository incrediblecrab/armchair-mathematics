```python
import sympy as S
from fractions import Fraction as F

# A type (h,s) is the independent s-blowup of the Cartesian power K_3^{square h}.
# Its degree, incident triangle count and edge codegree are 2*h*s, h*s^2 and s.
# Use the same vertex mass in the two types, by taking disjoint copies.
k, b = S.symbols("k b", positive=True)
types = [(k, 2*b), (2*k-4, b)]
ds = [2*h*s for h,s in types]
ts = [h*s*s for h,s in types]
ss = [s for h,s in types]
mean = lambda xs: sum(xs)/2
d, t = mean(ds), mean(ts)
q = S.factor(4*t/(3*d*d))
mu = S.factor(2*t/d)
var = S.factor(mean([(x-d)**2 for x in ds]))
# A,B,C equal n times relative losses in n,e,T respectively, at each root type.
A = [x+1 for x in ds]
B = [2*(x*x-u)/d for x,u in zip(ds,ts)]
C = [3*(x-s)*u/t for x,s,u in zip(ds,ss,ts)]
LQ = S.factor(mean([-2*a+y for a,y in zip(A,B)]))           # Q = n/d
LR = S.factor(mean([-a+2*y-z for a,y,z in zip(A,B,C)]))     # R = n*T/e^2
print("d,t,R,mu,var:", *map(S.factor,(d,t,q,mu,var)))
for name, expr in [("n * relative linear drift Q",LQ),
                   ("n * relative linear drift R",LR)]:
    print(name, "=", expr)
j = S.symbols("j", nonnegative=True)
for label, slack in [("LQ <= -2-b", -2-b-LQ), ("LR <= -1-b",-1-b-LR),
                     ("d decreases at high root", B[0]-A[0]),
                     ("d decreases at low root", B[1]-A[1])]:
    z = S.factor(slack.subs(k,j+40))
    n0,de = S.fraction(z)
    print(label, "for k>=40,b>=1:", S.Poly(S.expand(n0.subs(b,b+1)),j,b),
          "/", S.factor(de))

# Verify finite, not linearized, drifts with exact rationals. Replicating both
# populations changes n only. All three losses are obtained from transitivity
# and the two deletion identities, so no adjacency matrix needs to be built.
from math import lcm
for K, u in [(8,2),(40,1),(40,2**40)]:
    sub = {k:K,b:u}
    vals = lambda vec: [F(v.subs(sub)) for v in vec]
    av,bv,cv = map(vals,(A,B,C))
    N = 2*lcm(2*u*3**K,u*3**(2*K-4))
    qrat = [(1-a/N)**2/(1-y/N) for a,y in zip(av,bv)]
    rrat = [(1-a/N)*(1-z/N)/(1-y/N)**2 for a,y,z in zip(av,bv,cv)]
    print((K,u), "n/b * actual relative drift Q,R:",
          *[float(F(N,u)*(mean(r)-1)) for r in (qrat,rrat)])
```
