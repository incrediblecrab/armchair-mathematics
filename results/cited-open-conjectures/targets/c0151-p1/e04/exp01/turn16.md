```python
from itertools import permutations
from sympy.polys.rings import ring
from sympy import ZZ

# Continuous five-parameter check on the repeated five-cell sector, which
# contains the exceptional three-level bracelet and many strict cut failures.
R,*xs = ring("a,b,c,d,e",ZZ)
levels = [sum(xs[:i+1]) for i in range(5)]
A = [[int(4 <= (i-j)%15 <= 11) for j in range(15)] for i in range(15)]
K = [[sum(A[i][j] for j in range(k,15,5)) for k in range(5)] for i in range(5)]

def check(w):
    def q(h):
        wh = [x*y for x,y in zip(w,h)]
        return [sum(c*z for c,z in zip(row,wh) if c) for row in K]
    deg = q([1]*5)
    inc = [a*b for a,b in zip(w,deg)]
    N = 3*sum(w)
    P = 3*sum(inc)
    T = U = R.zero
    for i in range(5):
        for j in range(15):
            c = sum(w[k%5] for k in range(15) if A[i][k] and A[j][k])
            b = 3*w[i]*w[j%5]
            T += A[i][j]*b*c
            U += b*c*c
    deficit = 2*N*N-3*P
    E = [sum(inc[(i+j)%5] for j in range(3)) for i in range(5)]
    F = [4*N*N*(4*N*N-6*P-6*e)+81*e*e for e in E]
    cuts = [i for i,f in enumerate(F) if min(f.values())>=0]
    # Choose beta=3/N in s^- >= 2 beta (r^3-T)-beta^2 (U-r^4).
    # In the increasing convex expression 2 beta r^3+beta^2 r^4
    # take the tangent at the varying mean degree P/N, rather than at
    # the fixed Turan extremum. This keeps the numerator at low degree.
    coeff = 162*P**2*N**3+324*P**3*N
    const = 4*N**8-9*P*N**6-54*T*N**5-81*U*N**4-108*P**3*N**2-243*P**4
    result=[]
    qd=q(deg)
    for name,h in [("degree",deg),("shifted",[3*a+N*b for a,b in zip(qd,deg)])]:
        v = 3*sum(a*b*b for a,b in zip(w,h))
        u = 3*sum(a*b*c for a,b,c in zip(w,h,q(h)))
        J = coeff*u+const*v   # 9 N^6 v times the certified margin
        B = J-deficit*N**6*v
        result.append((name,sum(k<0 for k in J.values()),sum(k<0 for k in B.values())))
    return cuts,result

for p in permutations(range(5)):
    if p[0]==0 and p[1]<p[-1]:
        cuts,result=check([levels[k] for k in p])
        print(p,"fixed cuts",cuts,"negative-coefficient counts (margin, margin - deficit/3):",result,flush=True)
```
