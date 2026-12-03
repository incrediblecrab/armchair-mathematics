```python
from math import isqrt
import sympy as S

a,p,q,s = S.symbols("a p q s", positive=True, integer=True)
k,t = a+p+q,p+q
K,D = k+3*s,k+3*s-1
b = S.Matrix([a,p,q])
w = [a,p,q,s,s,s]
J = S.ones(3)
L = S.Matrix([[1,1,1],[0,1,1],[0,1,1]])
C = S.diag(0,1,1)
def block(T):
    return J.row_join(T).col_join(T.T.row_join(J))
def frob2(M):
    # Squared Frobenius norm after expanding each cell to its actual size.
    return S.expand(sum(w[i]*w[j]*M[i,j]**2 for i in range(6) for j in range(6)))
def check(expr):
    assert S.factor(expr) == 0, expr

u = S.symbols("u1:4")  # 1/sqrt(d_i) - 1/sqrt(D)
for name,A,B,sgn in [("original",L,C,1), ("switched",J-L,J-C,-1)]:
    even,odd = block(A+B),block(A-B)  # parity blocks of adjacency + identity
    check(frob2(even-S.ones(6))-4*s*t)
    check(frob2(odd)-(K**2-4*s*t))
    h = (A+B).T*b  # number of B-neighbours of one vertex in each X cell
    d = [S.expand(z+3*s-1) for z in h]
    assert [S.expand(z-D) for z in d] == [sgn*z for z in [-t,p,q]]
    loss = s*sum(h[i]*u[i]**2 for i in range(3)) + s**2*sum(
        (u[i]-u[j])**2 for i in range(3) for j in range(i))
    check(loss - (s*sum((d[i]+1)*u[i]**2 for i in range(3))-s**2*sum(u)**2))
    print(name, "verified: degree shifts", [S.factor(z-D) for z in d],
          "; ||even-J_K||_F^2=4st; ||odd||_F^2=K^2-4st; K-R loss identity")

# The positive degree shifts total t, as do the magnitudes of the negative ones.
# With v=sqrt(d_i/D), the following identities bound (1-v)^2 by
# (1-v^2) for v<=1 and by (v^2-1)^2/4 for v>=1.
v = S.symbols("v")
check(1-v**2-(1-v)**2-2*v*(1-v))
check((v**2-1)**2-4*(v-1)**2-(v-1)**3*(v+3))
check(2/K-5/(3*D)-(K-6)/(3*K*D))
check(K**2-12*s*k-(k-3*s)**2)
check((K-2*s*t/K)**2-(K**2-4*s*t)-(2*s*t/K)**2)
print("verified uniform comparison identities: d_i>=3, |d_i-D|<=D give",
      "K-R <= (4/3)(5/4)st/D <= 2st/K;",
      "K^2>=12sk>8st; (K-2st/K)^2-(K^2-4st)=(2st/K)^2")

def randic_interval(k,s,p,q,sgn,N=10**36):
    D = k+3*s-1
    ds = (D-sgn*(p+q),D+sgn*p,D+sgn*q)
    terms = [(k*(k-1),D*D)]
    for i,d in enumerate(ds):
        terms.extend([(2*s*(d-3*s+1),D*d),(s*(s-1),d*d)])
        terms.extend((2*s*s,d*f) for f in ds[:i])
    lo = hi = 0
    for m,z in terms:
        n = (N*m)**2
        l = isqrt(n//z)
        lo += l
        hi += l+(l*l*z!=n)
    return lo,hi

grid = {(k,s,p,q) for k in range(3,40) for s in range(1,(42-k)//3+1)
        for q in range(1,k-1) for p in range(1,min(q,k-1-q)+1)}
extra = {(k,s,p,q) for k in (10,100,1000,10**5,10**8)
         for s in (1,3,k,10*k,10**5)
         for p,q in ((1,1),(1,k-2),((k-1)//2,k//2),(k//5,k//3))}
switched = []
for z in sorted(grid | extra):
    x,y = (randic_interval(*z,sgn) for sgn in (1,-1))
    assert x[1]<y[0] or y[1]<x[0]
    if y[1]<x[0]:
        switched.append(z)
print("switched uniquely lower on these (k,s,p,q), original on all other tested tuples:", switched)
```
