```python
from math import comb
from itertools import product
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# All powers at i=0, m=1: the one s can come from 57, 17, or 18.
# N=D+E, G=E+F, H=G+l, n=A+r; d shifts (k,h,n) together.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(A,D,E,F,r,k,l,h):
    N,G,n = D+E,E+F,A+r
    H = G+l
    return ((F*C(N,k)+E*C(N-1,k))*C(n,l)*C(H-1,h-1)
            + D*C(N-1,k)*(C(n,l)*C(H,h)+C(n,l-1)*C(H-1,h)))

def direct(A,D,E,F,r):
    # Independent multiplication at a=0, truncating only s^2 and higher.
    factors = (
        (A+r,[(0,0,0,0),(0,1,0,0),(0,1,0,1)]),
        (D,[(0,0,0,0),(1,0,0,0),(0,0,1,0),(0,1,1,0)]),
        (E,[(0,0,0,0),(1,0,0,0),(0,0,0,1),(1,0,0,1),(0,0,1,1)]),
        (F,[(0,0,0,0),(0,0,0,1),(0,0,1,1)]))
    p = {(0,0,0,0):1}
    for power,ts in factors:
        for _ in range(power):
            q = {}
            for (k,l,m,h),coef in p.items():
                for x,y,z,t in ts:
                    if m+z <= 1:
                        pt = k+x,l+y,m+z,h+t
                        q[pt] = q.get(pt,0)+coef
            p=q
    checked=0
    for k,l,h in product(range(D+E+1),range(A+r+2),range(A+r+E+F+1)):
        assert p.get((k,l,1,h),0)==K(A,D,E,F,r,k,l,h),(A,D,E,F,r,k,l,h)
        checked+=1
    return checked

cases = list(product(range(3),range(3),range(3),range(3),range(4)))
print("direct checks of the one-mark formula:",sum(direct(*case) for case in cases))

# K_d = binom(N,k_d) binom(n_d+1,l) binom(H,h_d)
#       * J_d / (N H (n_d+1)).
# J_d is a nonnegative linear combination with weights (FN,E,D).
# Check raw K0^2 - K- K+ (stronger than the required factorial version).
R,k0,v0,h0,w0,u0,b0 = ring("k0,v0,h0,w0,u0,b0",ZZ)
k,v,h,w,U = k0+1,v0+1,h0+1,w0+1,u0+1
H = h+w
for zero in (False,True):
    l = R.zero if zero else b0+1
    # U = n+1-l. For l=0, n>=1 since r>=1.
    Uc = U+1 if zero else U
    n = Uc-1+l
    def pieces(d):
        return [(Uc+d)*(h+d),
                (v-d)*(Uc+d)*(h+d),
                (v-d)*(H*(Uc+d)+l*(w-d))]
    left,mid,right = [pieces(d) for d in (-1,0,1)]
    pos = (k+1)*(v+1)*(h+1)*(w+1)*n*(Uc+1)
    neg = k*v*h*w*(n+1)*Uc
    for i in range(3):
        for j in range(i,3):
            off = int(i!=j)
            det = (1+off)*pos*mid[i]*mid[j] - neg*(
                    left[i]*right[j]+off*left[j]*right[i])
            vals = list(det.values())
            bad = sorted((val,mon) for mon,val in det.items() if val<0)
            print("l=0" if zero else "l>=1","weight pair",i,j,"monomials",len(vals),
                  "min",min(vals,default=0),"negative count",len(bad),
                  "most negative",bad[:1],flush=True)
```
