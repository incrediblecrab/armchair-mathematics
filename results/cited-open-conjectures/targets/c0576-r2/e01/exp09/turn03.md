```python
from math import gcd

# Remove the height cutoff in the elliptic-quadric search. Normalize u=1.
# For normalized coefficients, actual Q(t) is Q_norm(s), s=u*t >= 1.
# Use integer interval bounds and certify the Taylor coefficients at s=1.
def cover(q, limit=120000):
    S=q*2**20
    n=q*q+1
    N=(q*q*n//2,(q+1)*n,q*q*n//2)
    a=n*S
    b=(q+1)*S
    upper=(q*S,S,S,(q+1)*S//q)
    stack=[((0,0,0,0),upper)]
    visited=pruned=certified=0
    worst=None
    while stack and visited<limit:
        lo,hi=stack.pop()
        visited+=1
        v=lo[0]; w=hi[0]; c=lo[1:]; C=hi[1:]
        H=tuple(a-j*b-(q+1-j)*v for j in range(3))
        h=tuple(a-j*b-(q+1-j)*w for j in range(3))
        if (min(y+q*z for y,z in zip(H,C))<0 or
            c[1]+q*c[0]>w or c[1]+q*c[2]>b or
            (q%2 and max((q+1)*(c[0]+c[2]),4*c[1]+(q-1)*(c[0]+c[2]))>2*w) or
            (q%2==0 and max((q+1)*c[1],c[1]+q//2*(c[0]+c[2]))>w)):
            pruned+=1
            continue
        # The maximum of z^2*(3H+2q*z) on a nonnegative interval
        # is at an endpoint; its only possible positive extremum is a minimum.
        V=a**3-n*(b**3+q*w**3)-sum(
            k*max(z*z*(3*y+2*q*z) for z in ends)
            for k,y,ends in zip(N,H,zip(c,C)))
        V=max(0,V)  # Only the part of this box with true V>0 matters.
        def minquad(l,u,h):
            if 2*l>=-h: return l*(l+h)
            if 2*u<=-h: return u*(u+h)
            return (-h*h)//4
        W=(-6*a*a+3*n*(b*b+q*v*v)+3*sum(
            k*minquad(l,u,y) for k,l,u,y in zip(N,c,C,h)))*S
        X=(11*a-2*n*(b+q*w)+(2*q-3)*sum(k*z for k,z in zip(N,c)))*S*S
        coeff=(V+W+X-6*S**3,3*V+2*W+X,3*V+W)
        if min(coeff)>=0:
            certified+=1
            if worst is None or coeff[0]<worst: worst=coeff[0]
            continue
        # The nonuniform split priority reflects the influence of v and
        # the much smaller number of tangent lines than secant/external lines.
        weights=(8,2*q,4,2*q)
        i=max(range(4),key=lambda j:(hi[j]-lo[j])*weights[j])
        mid=(lo[i]+hi[i])//2
        if mid==lo[i]:
            stack.append((lo,hi))
            break
        L=lo[:i]+(mid,)+lo[i+1:]; U=hi[:i]+(mid,)+hi[i+1:]
        stack.extend(((lo,U),(L,hi)))
    g=gcd(worst or 0,S**3)
    print("q",q,"boxes",visited,"pruned",pruned,"certified",certified,
          "pending",len(stack),"Q(1) lower bound on certified boxes",
          (worst//g,S**3//g) if worst is not None else None,
          "sample pending box / scale", (stack[-1],S) if stack else None,flush=True)

for q in (3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,101,256,1024):
    cover(q)

# q=2: h2+2c2>=0, c2<=v imply v>=1; h1+2c1>=0
# and c1+2c2<=3 imply v<=3/2. Then h0=5-3v>=0.
# Each other line contribution -z^2*(3h+4z) is <= (-h)^3/4.
import sympy as sp
d=sp.symbols('d')
v=1+d
U=125-5*(27+2*v**3)+10*(1+v)**3/4+15*(2*v-2)**3/4
print("q=2 volume upper bound with 0<=d=v-1<=1/2:",sp.factor(U))
```
