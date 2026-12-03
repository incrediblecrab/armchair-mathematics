```python
import itertools, math
from fractions import Fraction
import numpy as np
import sympy as S

# Necessary tests for a universal shared Gram: add one light vertex to
# an arbitrary complete tripartite core. Split the first two parts into
# neighbors/nonneighbors of the light vertex; it misses the third part.
# The shared Gram is tight on the core, so a positive first derivative
# of the squared-norm excess already rules it out.
pairs = list(itertools.combinations(range(6),2))
part = [0,0,1,1,2]
A = np.zeros((6,6),dtype=np.int64)
for i,j in pairs:
    A[i,j]=A[j,i]=int(part[i]!=part[j]) if j<5 else int(i in (0,2))
i,j=np.triu(A,1).nonzero()
c=2*A[i]+A[j]
u,v,o=np.array([0,1,-1,0])[c],np.array([0,1,1,-2])[c],(c==0).astype(np.int64)
outer=lambda a,b:a[:,:,None]*b[:,None,:]
B=np.stack([3*outer(u,u)+outer(v,v),outer(v,o)+outer(o,v),outer(o,o)],axis=1)
B=B.reshape(len(i),-1)
n0=30
weights=[]
for a in range(n0+1):
    for b in range(a+1):
        k=n0-a-b
        if k<0 or 18*(a*b+k*(a+b))<=4*n0**2:
            continue
        for ai in range(a+1):
            for bi in range(b+1):
                weights.append((ai,a-ai,bi,b-bi,k,0))

# On the core X(0)=4m0, where X=6m(A+Y). For an old root edge
# no core vertex has pattern 00. Thus the derivative only involves q
# linearly, with nonnegative coefficient, and p at most quadratically.
# q>=p^2 makes q=p^2 the least restrictive necessary choice.
Cs=[]
for start in range(0,len(weights),512):
    w=np.array(weights[start:start+512],dtype=np.int64)
    ew=w[:,i]*w[:,j]
    ew1=w[:,i]*(j==5)
    m,d=ew.sum(1),ew1.sum(1)
    X=(ew@B).reshape(-1,3,6,6)
    X[:,0]+=6*m[:,None,None]*A
    X1=(ew1@B).reshape(-1,3,6,6)
    X1[:,0]+=6*d[:,None,None]*A
    assert np.all((X[:,0,:5,:5]-4*m[:,None,None])*(w[:,:5,None]*w[:,None,:5])==0)
    assert np.all(X[:,2,5,:5]*w[:,:5]==0)
    core=8*m[:,None]*np.einsum("ni,nkij,nj->nk",w,X1,w)
    x0,xp=X[:,0,5,:],X[:,1,5,:]
    const=core[:,0]+2*(w*x0*x0).sum(1)-32*n0*m*(m+n0*d)
    lin=core[:,1]+4*(w*x0*xp).sum(1)
    quad=2*(w*xp*xp).sum(1)
    assert min(core[:,2])>=0
    Cs.extend(zip(const.tolist(),lin.tolist(),(quad+core[:,2]).tolist()))
print("exact one-vertex perturbations",len(Cs))

# Add exact, non-infinitesimal restrictions from the hub plus two
# disjoint edges. Here also the excess is nondecreasing for q>=0.
# At hub weight 9 the polynomial is from a direct 5-type contraction.
p=S.Symbol("p")
hub=46960-43200*p+(320+3280)*p**2+8*p**4
hub_roots=S.Poly(hub,p).intervals(eps=S.Rational(1,10**18))
print("hub-weight-9 necessary polynomial",hub,"root intervals",hub_roots)

lower=(-float("inf"),None)
upper=(float("inf"),None)
impossible=[]
for h,(a,b,c2) in enumerate(Cs):
    if c2:
        D=b*b-4*a*c2
        if D<0:
            impossible.append(h)
            continue
        L=(-b-math.sqrt(D))/(2*c2)
        U=(-b+math.sqrt(D))/(2*c2)
    elif b:
        L,U=(-a/b,float("inf")) if b<0 else (-float("inf"),-a/b)
    else:
        if a>0: impossible.append(h)
        continue
    if L>lower[0]: lower=(L,h)
    if U<upper[0]: upper=(U,h)

def show(label,idx):
    a,b,c2=Cs[idx]
    g=math.gcd(a,b,c2) or 1
    pol=(a+b*p+c2*p**2)/g
    print(label,"core weights",weights[idx][:-1],"primitive derivative",S.expand(pol),
          "real roots",S.solve(pol,p))
if impossible:
    show("no possible shared Gram even at first order",impossible[0])
for lab,(val,idx) in (("lower",lower),("upper",upper)):
    if idx is not None:
        print(lab,"approx",val)
        show(lab,idx)
for pp in (Fraction(1),Fraction(6,5),Fraction(5,4),Fraction(4,3),Fraction(3,2),Fraction(2)):
    a,b=pp.numerator,pp.denominator
    fail=sum(v0*b*b+v1*a*b+v2*a*a>0 for v0,v1,v2 in Cs)
    print("p",pp,"derivative failures",fail,"hub excess at q=p^2",S.factor(hub.subs(p,S.Rational(a,b))))
```
