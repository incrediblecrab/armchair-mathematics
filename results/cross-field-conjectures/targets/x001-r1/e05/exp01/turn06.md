```python
from itertools import permutations, product
from fractions import Fraction as F
from collections import Counter
from math import isqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Test the stronger upper bound B=sqrt(d1^2+d2^2), attained by the two axes.
# After dividing W by B, its entries are x,y,gamma, x^2+y^2=1.
# Check gamma=1/5; every ray norm is monotone in gamma. Vary Alice's
# planar length l throughout [0,1], so c=sqrt(1-l^2) is unrestricted.
tail=list(product((-1,1),repeat=2))
def canon(v):
    return v if next(x for x in v if x)>0 else tuple(-x for x in v)
def orb(h):
    return {canon((h[0],y*h[1],*(h[2+tail.index((i*y,j*z))] for i,j in tail))) for y,z in tail}

raw=set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(permutations(map(int,typ))):
        ix=[i for i in range(6) if v[i]]
        for signs in product((-1,1),repeat=len(ix)-1):
            h=list(v)
            for i,z in zip(ix[1:],signs):
                h[i]*=z
            raw.add(tuple(h))
R=sorted({min(orb(h)) for h in raw})
S=sorted({min(orb((1,)+s)) for s in product((-1,1),repeat=5)})
A4=np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orb(t))//len(orb(t))
              for t in S] for h in R],dtype=np.int64)
H=np.array(R,dtype=np.int64)
I,J=H[:,:2].T
P,Q,T=H[:,2:].sum(axis=1),H[:,2:]@np.array([i for i,j in tail]),H[:,2:]@np.array([j for i,j in tail])
s8=[0,1,2,3,6,7,8,9]
q2=np.array([2,1,0,1,1,0,1,2],dtype=np.int64)
special=[]; axis=[]
for k,h in enumerate(R):
    if abs(I[k])==abs(J[k])==1 and not any(h[2:]):
        assert np.all(A4[k]==4)
        axis.append(k)
    elif not I[k] and not J[k] and sum(map(bool,h[2:4]))==sum(map(bool,h[4:]))==1 and max(map(abs,h))==1:
        assert np.array_equal(A4[k,s8],4*(q2 if P[k] else 2-q2))
    elif not I[k] and not J[k] and all(abs(x)==1 for x in h[2:]) and max(abs(P[k]),abs(Q[k]))==4:
        assert np.array_equal(A4[k,s8],8*(q2 if P[k] else 2-q2))
    else:
        continue
    special.append(k)
assert (len(raw),len(R),len(S),len(special),len(axis))==(3254,848,10,7,1)

D=100000
den=10000000
gamma=F(1,5)
def fl(x): return x.numerator//x.denominator
def ce(x): return -fl(-x)
def cs(p): return (1-p*p)/(1+p*p),2*p/(1+p*p)
def sqrtup(x):
    return 0 if not x else 1+isqrt((x.numerator-1)//x.denominator)
other=[i for i in range(len(R)) if i not in special]
notaxis=[i for i in range(len(R)) if i not in axis]
mat0=A4[notaxis]
mat1=A4[other][:,s8]
mats=[mat0,mat1,mat1]
aub=[np.c_[-mat0/4,np.ones(len(mat0))]]+[np.c_[np.vstack((-mat1/4,sg*q2/2)),np.ones(len(mat1)+1)] for sg in (1,-1)]
eqs=[np.array([[1.]*n+[0.]]) for n in (10,8,8)]
def find(mode,bup,lim=0):
    mat=mats[mode]; n=mat.shape[1]
    sg=-1 if mode==2 else 1
    rhs=-bup/D if mode==0 else np.r_[-bup/D,sg*lim/D]
    r=linprog([0]*n+[-1],A_ub=aub[mode],b_ub=rhs,A_eq=eqs[mode],b_eq=[1.],
              bounds=[(0,None)]*n+[(None,None)],method="highs-ds")
    if not r.success:
        raise ArithmeticError(r.message)
    if r.x[-1]<-1e-8:
        return None
    w=np.maximum(0,r.x[:n]); w*=den/w.sum()
    m=np.floor(w).astype(np.int64)
    m[np.argsort(-(w-m))[:den-int(m.sum())]]+=1
    assert min(m)>=0 and m.sum()==den
    if mode and sg*(int(q2@m)*D-2*den*lim)>0:
        return None
    if np.any((mat@m)*D<4*den*bup):
        return None
    return tuple(map(int,m))

def certify(box):
    p0,p1,r0,r1,l0,l1=box
    au,bl=cs(p0); al,bu=cs(p1)
    xu,yl=cs(r0); xl,yu=cs(r1)
    amin,amax=fl(D*l0*al),ce(D*l1*au)
    bmin,bmax=fl(D*l0*bl),ce(D*l1*bu)
    ia=np.maximum(abs(D*I+amin*P),abs(D*I+amax*P))**2
    jb=np.maximum(abs(D*J+bmin*Q),abs(D*J+bmax*Q))**2
    w0,w1=fl(D*xl*xl),ce(D*xu*xu)
    tc=ce(D**2*gamma**2*(1-l0*l0))*T**2
    assert D*(int(ia.max())+int(jb.max())+int(tc.max()))<2**63
    n3=np.maximum(w0*ia+(D-w0)*jb,w1*ia+(D-w1)*jb)+D*tc
    bup=np.ceil(np.sqrt(n3.astype(float)/D)).astype(np.int64)
    assert D*(int(bup.max())+1)**2<2**63
    bup+=(D*bup*bup<n3)
    assert np.all(D*bup*bup>=n3)

    if l1<1:
        m=find(0,bup[notaxis])
        if m is not None:
            return ("one",m)

    # For A=l, X0=cos(alpha)*x, Y0=sin(alpha)*y, the 6 non-axis
    # exceptional rays require no more than q>=f(X0), 1-q>=f(Y0),
    # where f(X)=sqrt(l^2 X^2+(1-l^2) gamma^2).
    # If gamma<=min(X0,Y0), f(X0)+f(Y0)<=X0+Y0<=1 and each f grows in l.
    assert min(al*xl,bl*yl)>=gamma
    def bound(X):
        return sqrtup(D**2*(l1*l1*X*X+(1-l1*l1)*gamma**2))
    low=D-bound(bu*yu)
    high=bound(au*xu)
    m=find(1,bup[other],low)
    if m is not None:
        if sum(int(x)*y for x,y in zip(q2,m))*D>=2*den*high:
            return ("eight",m)
        n=find(2,bup[other],high)
        if n is not None:
            return ("segment",m,n)
    if l1==1:
        m=find(0,bup[notaxis])
        if m is not None:
            return ("one",m)
    return None

root=(F(1,4),F(1,2),F(1,4),F(1,2),F(0),F(1))
queue=[(0,root)]
good=Counter(); bad=Counter(); modes=Counter(); least={}; fails=[]
start=monotonic()
while queue and monotonic()-start<242:
    depth,box=queue.pop()
    cert=certify(box)
    if cert is not None:
        good[depth]+=1
        modes[cert[0]]+=1
        if cert[0] not in least or depth<least[cert[0]][0]:
            least[cert[0]]=(depth,tuple(map(str,box)),cert)
        continue
    if depth>=24:
        bad[depth]+=1
        if len(fails)<3:
            fails.append(tuple(map(str,box)))
        continue
    widths=[float(box[1]-box[0])*2*max(float(box[5]),.2),float(box[3]-box[2])*2,float(box[5]-box[4])]
    j=2*max(range(3),key=widths.__getitem__)
    mid=(box[j]+box[j+1])/2
    left=list(box); right=list(box)
    left[j+1]=mid; right[j]=mid
    queue.extend([(depth+1,tuple(right)),(depth+1,tuple(left))])
for depth,box in queue:
    bad[depth]+=1
area=sum((F(n,2**i) for i,n in good.items()),F(0))
assert area+sum((F(n,2**i) for i,n in bad.items()),F(0))==1
print("Normalized optimum exactly 1 (unnormalized sqrt(1-d3^2)): certified (p,r,l) volume fraction",area,
      "good",dict(sorted(good.items())),"bad",dict(sorted(bad.items())),
      "pending",len(queue),"modes",dict(modes),"elapsed",round(monotonic()-start,1),
      "samples",least,"unresolved",fails,flush=True)
```
