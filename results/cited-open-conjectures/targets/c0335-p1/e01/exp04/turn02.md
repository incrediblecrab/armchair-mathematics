```python
from decimal import Decimal, getcontext
from fractions import Fraction as Q
import sympy as sp

getcontext().prec = 70

def F(q, b, R, a, s):
    leaf = (1/q, 0, 0)
    def attach(x):
        A, B, C = x
        den = 1 + 2*A
        return A/den, (A+B)/den, C + (A+2*B-2*B*B)/den
    def node(*groups):
        return tuple(v + sum(k*x[i] for k, x in groups)
                     for i, v in enumerate(leaf))
    reg = [attach(leaf)]
    for h in range(1, R):
        reg.append(attach(node((b, reg[-1]))))
    x = reg[R-a-1]
    for d in range(a-1, s, -1):
        x = attach(node((1, x), (b-1, reg[R-d-1])))
    x = attach(node((2, x), (b-2, reg[R-s-1])))
    for d in range(s-1, 0, -1):
        x = attach(node((1, x), (b-1, reg[R-d-1])))
    A, B, C = node((1, x), (b, reg[R-1]))
    return (1-B)**2-A*C

# Independent base-case verification using the literal shortest-path matrices.
V = [()]
for depth in range(4):
    V += [v+(i,) for v in V if len(v)==depth
          for i in range(3 if depth==0 else 2)]
def lca(u, v):
    return next((i for i,(x,y) in enumerate(zip(u,v)) if x!=y), min(len(u),len(v)))
K = sp.Matrix([[lca(u,v) for v in V] for u in V])
D = sp.Matrix([[len(u)+len(v)-2*lca(u,v) for v in V] for u in V])
q = Q(447,2)
M = 447*sp.eye(len(V))-2*D
H = 447*sp.eye(len(V))+4*K
G = 2*M.inv(method="DM")
row = V.index((2,1,1,1))
lam = {}
for s, other in [(2,(2,1,0)), (1,(2,0,1))]:
    deleted = [i for i,v in enumerate(V) if len(v)==4 and v[:3] in ((2,1,1),other)]
    keep = [i for i in range(len(V)) if i not in deleted]
    f = Q(int(M.extract(keep,keep).det(method="domain-ge")),
          int(H.extract(keep,keep).det(method="domain-ge")))
    assert f == F(q,2,4,3,s)
    lam[s] = sum(G[row,j] for j in deleted)
    print("base q=447/2, LCA depth", s, "exact F =", f, flush=True)

# Test the proposed formula for the change in the deleted-set row sum
# of (qI-D_full)^(-1): lambda_t - lambda_(a-1) = m sum p_(R-d).
A = z = 1/q
p = []
for h in range(4):
    den = 1+2*A
    p.append(2*z*z/den)
    A, z = 1/q+2*A/den, z/den
assert lam[1]-lam[2] == 2*p[2]
print("base exact inverse row-sum increment:", lam[1]-lam[2], flush=True)

count = 0
for b in (2,3,4,8):
    per_b = 0
    for R in range(4,13):
        for a in range(3,R):
            n = 1+(b+1)*(b**R-1)//(b-1)-2*b**(R-a)
            scale = 10**(len(str(n))+4)
            lo, hi = Decimal(0), Decimal(2*R*n)
            for _ in range(108):
                mid = (lo+hi)/2
                if F(mid,b,R,a,a-1)>0:
                    hi = mid
                else:
                    lo = mid
            sep = Q(int((lo+hi)*scale/2)+1,scale)
            assert F(sep,b,R,a,a-1)>0
            for t in range(1,a-1):
                ft = F(sep,b,R,a,t)
                if ft >= 0:
                    print("not separated:", (b,R,a,t), "q", sep, flush=True)
                else:
                    per_b += 1
            if (b,R,a) in ((3,7,5),(4,9,6),(8,12,11)):
                print("shared separator", (b,R,a), "n", n, "q", sep, flush=True)
    count += per_b
    print("b", b, "exact strict comparisons rho_C < q < rho_T:", per_b, flush=True)
print("total certified comparisons:", count)
```
