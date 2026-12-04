```python
from math import comb, lcm
from sympy.polys.rings import ring
from sympy import ZZ, QQ
import numpy as np

R,d,X,Y,T = ring("d,X,Y,T", ZZ)

# Certify nonnegative coefficients in powers of d>=0 and in the
# Bernstein bases of X,Y,T in [0,1]. Allow dyadic subdivision.
def certify(P, depth=12):
    terms = P.to_dict()
    deg = [max(i[a] for i in terms) for a in range(4)]
    A = np.zeros(tuple(z+1 for z in deg), dtype=object)
    for i,c in terms.items():
        A[i] = int(c)
    for ax,h in enumerate(deg[1:],1):
        den = lcm(*(comb(h,i) for i in range(h+1)))
        mat = np.array([[comb(j,i)*(den//comb(h,i)) if i<=j else 0
                         for i in range(h+1)] for j in range(h+1)],dtype=object)
        A = np.moveaxis(np.tensordot(mat,A,axes=([1],[ax])),0,ax)
    axes = [i for i in (1,2,3) if deg[i]]
    stack = [(A,0)]
    count, md = 0,0
    while stack:
        A,h = stack.pop()
        if A.min()>=0:
            count += 1
            md = max(h,md)
            continue
        if h>=depth or not axes:
            return ("not certified",deg,h)
        ax = axes[h%len(axes)]
        a = np.moveaxis(A,ax,0)
        z = len(a)-1
        L,U = np.empty_like(a),np.empty_like(a)
        for i in range(z+1):
            L[i],U[z-i] = a[0]*2**(z-i),a[-1]*2**(z-i)
            a = a[1:]+a[:-1]
        stack.extend((np.moveaxis(child,0,ax),h+1) for child in (L,U))
    return ("certified",deg,count,md)

# Exploit the ordinary-line bound even for nonuniform plane weights.
# Normalize by u; x=v/u, k=1/u, c=plane weight/u, t=mean(c).
# All c lie in [l,U], l=1+qx, U=s+qx-q*l; t in [l,(s+qx)/m].
# Write 6Q/u^3 = V/u^3 + k*f. For large x use Jensen on f.
# For small x use (U-c)(c-l)^2>=0 on V to cancel the second moment
# in f+lambda*V/u^3, lambda=3/(U+2l), which has k*lambda<1.
def cleared_bounds(q,cut):
    m,s = q+1,q*q+1
    n = q*m
    ans = []
    for large in (False,True):
        e = cut+(q*q-1-cut)*X if large else cut*X  # e=nx
        K,L = e*T,n+q*e                            # nk,n*l
        U = s*n+q*e-q*L                            # n*U
        H = m*L+(s*n+q*e-m*L)*Y                    # mn*t
        G = U+2*L
        w1 = 1+e
        base = (3*s*(s*n**2*(w1-2)+n*(n+e**2)-n*H*w1)
                +s*K*(n*(11+(2*q-3)*w1)-2*H)-6*K**2)
        if large:
            P = m*base+3*s*H**2
        else:
            P = G*base+3*s*(n**3*s**2-3*s*n**2*(n+e**2)
                      -2*q*n*(n**2+e**3)+(3*n*(n+e**2)+2*L*U+L**2)*H-m*L**2*U)
        ans.append(certify(P))
    return ans

for start in (4,5,6,8,12,20):
    for cut in (3,2,4):
        res=cleared_bounds(start+d,cut)
        print("all q >=",start,"cut nx =",cut,"low/high",res,flush=True)
        if all(r[0]=="certified" for r in res):
            break
    if all(r[0]=="certified" for r in res):
        break

# q=2: write b for the lower realized plane weight, B for the higher.
# If an ordinary line lies in >=2 heavy planes, B <= l+(s+qx-m*l)/2.
# The concave decreasing plane contribution is bounded below by the
# chord on [l,l+(s+qx-m*l)/2] evaluated at the mean upper bound.
# Otherwise any two heavy planes meet in a spread line; all heavy
# planes contain the same spread line, so j<=m. Worst case at j=m,
# B=s+qx-q*b, and then concavity in b reduces to its two endpoints.
r,z,xx,yy,tt=ring("z,xx,yy,tt", QQ)
q,m,s,n,N=2,3,5,6,15
x,k=xx*QQ(1,2),xx*tt*QQ(1,2)
l=1+q*x
mu=(s+q*x)*QQ(1,m)
U=s+q*x-q*l
w1,w2,w3=1+n*x,1+n*x**2,1+n*x**3
def uniform(c):
    V=s**3-3*s*s*w2-2*q*s*w3+N*(3*c*w2-c**3)
    f=3*s*(-2*s+m*c**2+w2+(s-m*c)*w1)+k*(11*s-2*N*c+(2*q-3)*s*w1)-6*k**2
    return V+k*f
for name,P in (("uniform mean",uniform(mu)),
               ("j<=m",(N-m)*uniform(l)+m*uniform(U)),
               ("chord",(N-2*s)*uniform(l)+2*s*uniform((l+U)*QQ(1,2)))) :
    den=lcm(*(int(c.denominator) for c in P.to_dict().values()))
    P=R.from_dict({i:int(c*den) for i,c in P.to_dict().items()})
    print("q=2",name,certify(P),flush=True)
```
