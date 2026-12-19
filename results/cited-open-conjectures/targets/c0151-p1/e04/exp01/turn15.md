```python
from itertools import permutations
from sympy.polys.rings import ring
from sympy import ZZ

A = [[int(4 <= (i-j)%15 <= 11) for j in range(15)] for i in range(15)]
def data(w):
    def Q(h):
        return [sum((w[j]*h[j] for j in range(15) if row[j]),0) for row in A]
    N = sum(w)
    deg = Q([1]*15)
    inc = [a*b for a,b in zip(w,deg)]
    P = sum(inc)
    T = U = 0
    for i in range(15):
        for j in range(i,15):
            c = sum(w[k] for k in range(15) if A[i][k] and A[j][k])
            b = (1 if i==j else 2)*w[i]*w[j]
            T += A[i][j]*b*c
            U += b*c*c
    E = [sum(inc[(i+j)%15] for j in range(3)) for i in range(5)]
    F = [4*N*N*(4*N*N-6*P-6*e)+81*e*e for e in E]
    h = [3*a+N*b for a,b in zip(Q(deg),deg)]
    u = sum(a*b*c for a,b,c in zip(w,h,Q(h)))
    v = sum(a*b*b for a,b in zip(w,h))
    return N,P,T,U,F,u,v

def signs(p):
    return sum(k>0 for k in p.values()),sum(k<0 for k in p.values())

R,x,y,z = ring("x,y,z",ZZ)
word = [0,0,1,2,1]*3
for order in [(0,1,2),(1,2,0),(2,1,0)]:
    if order==(0,1,2):
        levels=[x,y,z]
    else:
        levels=[None]*3
        for i,k in enumerate(order):
            levels[k]=[x+y+z,y+z,z][i]
    a,b,c=levels
    w=[a+(b if k>=1 else 0)+(c if k==2 else 0) for k in word]
    N,P,T,U,F,u,v=data(w)
    ell=u**3-T*v**3
    d=(U*v**4-u**4)*v**2
    cert=9*ell**2-(9*P-4*N*N)*d
    stronger=cert-(2*N*N-3*P)*d
    print("exceptional bracelet,",("entire cone" if order==(0,1,2) else order),
          "sign counts of ell,d,cert,stronger:",[signs(q) for q in (ell,d,cert,stronger)],
          "pure power terms of d:",[(m,int(k)) for m,k in d.items() if max(m)==sum(m)])

# Any period-five vector belongs to one of twelve coordinate-order cones.
# First try fixed cuts, then a lower-degree sufficient moment certificate:
# s- >= 2 beta (r^3-T) - beta^2 (U-r^4), beta=3/N, r<=rho.
# Linearize the convex r-dependent terms at 2N/3; the result is
# s+ <= 4N^2/9 whenever J>=0 for the rational Rayleigh quotient r=u/v.
R,*xs=ring("a,b,c,d,e",ZZ)
levels=[sum(xs[:i+1]) for i in range(5)]
for p in permutations(range(5)):
    if p[0]!=0 or p[1]>p[-1]:
        continue
    w=[levels[k] for k in p]*3
    N,P,T,U,F,u,v=data(w)
    J=168*N**3*u-(76*N**4+9*P*N*N+54*N*T+81*U)*v
    bigger=J-(2*N*N-3*P)*N*N*v
    print("period-five order",p,"cuts coefficientwise nonnegative:",
          [i for i,f in enumerate(F) if signs(f)[1]==0],
          "linearized moment negative terms:",signs(J)[1],
          "stronger negative terms:",signs(bigger)[1])
```
