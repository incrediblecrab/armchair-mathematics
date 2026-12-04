```python
import itertools
from fractions import Fraction as F
import numpy as np

# Extend the previous endpoint certificate: only the mean of the first five
# a_j needs to be >=19/20, and q need only be >=7/8.
sg = [(1,)+s for s in itertools.product((-1,1), repeat=5)]
w = [1/(F(abs(sum(s)))-F(5,4)) if sum(s) else F(0) for s in sg]
c0 = sum(w)/32
c1 = sum(wi*s[0]*s[1] for wi,s in zip(w,sg))/32
lam = max(c0+5*c1,c0-c1)
B = 1+5*(1-F(19,20)**2)
cost = F(5,16)*F(6,5)+B*lam/2
allow = F(15,8)/(2+F(1,14))
assert cost < allow
print("endpoint wedge: mu>=19/20, q>=7/8;", cost, "<", allow, flush=True)

# Certified interval cover for the rest. All real quantities in the code
# are enclosed using integers in units 1/H. The floating sqrt seed is
# checked against the exact integer square before being used.
H = 2**20
def up(a,b):
    return (a*b+H-1)//H
def dn(a,b):
    return a*b//H
def rt(n):
    assert np.all((0 <= n) & (n < 128*H))
    x = n*H
    z = np.sqrt(x).astype(np.int64)
    assert np.all((z*z<=x) & (x<(z+1)*(z+1)))
    return z+(z*z<x)
def psi(f):
    m = 5*f//H
    return (m*H**2+(5*f-m*H)**2-5*f*f+H-1)//H

# b=a6, f=(mu-b)/(1-b), h=||mean(v[:5])||^2/(1-mu^2).
# The maximum centered axial variance is (1-b)^2 psi(f), where
# psi(f)=floor(5f)+frac(5f)^2-5f^2, convex between consecutive fifths.
def classify(box):
    q,Q,b,B,f,F_,h,J = box.T
    ml = b+dn(H-b,f)
    mh = B+up(H-B,F_)
    wedge = (20*ml>=19*H) & (8*q>=7*H)
    v = np.maximum(psi(f),psi(F_))
    for m in range(1,5):
        v = np.maximum(v,np.where((5*f<=m*H)&(5*F_>=m*H),
                                   (m*(5-m)*H+4)//5,0))
    V = up(up(H-b,H-b),v)
    mu2 = up(mh,mh)
    b2 = up(B,B)
    tmu = H-dn(ml,ml)
    tb = H-dn(b,b)
    A2 = np.minimum(6*H, 5*mu2+V+b2)
    rms = np.maximum(6*(H-q)+up(2*q-H,A2),6*(H-Q)+up(2*Q-H,A2))
    jensen = 64*rms <= 225*H

    # Conditional on |sum(first five signs)|=k and on the aligned sign
    # of s6, replace mean norm by RMS. A pair of conditional mean squares
    # has the form mid +/- 2k L, with worst L the smallest feasible
    # absolute axial-plus-transverse correlation.
    corr = rt(up(up(J,tmu),tb))
    llo = np.maximum(0,dn(q,dn(ml,b))-up(H-q,corr))
    weighted = np.zeros_like(q)
    for k,num,den,p in ((1,6,5,10),(3,4,5,5),(5,0,1,1)):
        # c=(25-k^2)/20=num/den, coefficient of h is k^2-5c.
        slope = den*k*k-5*num
        coeff = (5*num*H+slope*(J if slope>=0 else h)+den-1)//den
        scatter = (num*up(2*Q-H,V)+den-1)//den
        trans = up(H-q,up(tmu,coeff)+tb)
        mid = up(Q,k*k*mu2+b2)+trans+scatter
        paired = rt(mid+2*k*llo)+rt(np.maximum(0,mid-2*k*llo))
        # Also bound the roots separately, keeping the small difference
        # (k*mu-b)^2 intact. At maximal paired value the effective
        # correlation lies between 0 and q*mu*b.
        hi = k*mh+B
        dif = np.maximum(np.abs(k*ml-B),np.abs(k*mh-b))
        separate = (rt(up(Q,up(hi,hi))+trans+scatter)
                    +rt(up(Q,up(dif,dif))+trans+scatter+2*k*up(H-q,corr)))
        weighted += p*np.minimum(paired,separate)
    # Objective <= weighted/(32H); beta=60/32.
    return wedge,jensen,weighted,ml,mh

root=np.array([[75*H//128,H,0,H,0,H,0,H]],dtype=np.int64)
boxes=root
count=np.zeros(3,dtype=np.int64)
max_cert=0
for depth in range(60):
    children=[]
    for start in range(0,len(boxes),40000):
        z=boxes[start:start+40000]
        wedge,jens,w,ml,mh=classify(z)
        ok=(w<=60*H) & ~wedge & ~jens
        if ok.any(): max_cert=max(max_cert,int(w[ok].max()))
        count += [wedge.sum(),(jens & ~wedge).sum(),ok.sum()]
        z=z[~(wedge|jens|ok)]
        if not len(z): continue
        widths=z[:,1::2]-z[:,::2]
        priority=widths*np.column_stack((np.full(len(z),2*H),
                         np.full(len(z),H),H-z[:,2],H-z[:,0]))
        priority[widths<=1]=-1
        idx=2*priority.argmax(axis=1)
        row=np.arange(len(z))
        mid=(z[row,idx]+z[row,idx+1])//2
        if np.any(mid<=z[row,idx]):
            print("unresolved at finest precision:",z[0],flush=True)
            raise SystemExit
        left=z.copy(); right=z.copy()
        left[row,idx+1]=mid
        right[row,idx]=mid
        children.extend((left,right))
    n=sum(map(len,children))
    if depth%4==0 or not n:
        print("depth",depth,"next",n,"certified leaves",count.tolist(),flush=True)
    if not n:
        print("EXACT FULL COVER; largest grouped cap",F(max_cert,32*H),
              "of",F(15,8),"; leaves",sum(count),flush=True)
        break
    if n>1400000:
        print("frontier too large; example",children[0][0],flush=True)
        break
    boxes=np.concatenate(children)
```
