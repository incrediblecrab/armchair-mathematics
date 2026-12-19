```python
from itertools import product
from fractions import Fraction as F
from collections import Counter
import hashlib, math
import numpy as np

# Rebuild the GLOBAL coarse tree whose bytes did not persist across runs.
# Check its published digest before treating any of its zero leaves as gaps.
# Then enumerate BOTH systoles at EVERY rational gap midpoint, rather than
# picking a sample. Distinguish genuine KZ/chart midpoints from overcoverage.
D=2048
W=576
N=16
K=2*W
def require(b,msg):
    if not b: raise AssertionError(msg)

L=[v for v in product((-1,0,1),repeat=3) if v>(0,0,0)]
V=np.array(L,dtype=np.int64).T
# Uniform exact enumeration bound, valid for every orientation:
# lambda_p <= sqrt(3), lambda_d <= sqrt(3)/s (first and last columns).
# A label coordinate is bounded by the Euclidean length of the
# corresponding inverse row times that systole. The following are upper
# bounds on squared lengths of those rows throughout the entire root.
r0,r1,s0,s1=F(55,64),F(9,8),F(3,4),F(35,36)
du2=[1+(F(1,2)/r0)**2+(F(3,4)/s0)**2,1/r0**2+(F(1,2)/s0)**2,1/s0**2]
pr2=[1,F(1,4)+r1**2,F(1,4)+r1**2/4+s1**2]
assert max(3*t for t in du2)<9 and max(3*t/s0**2 for t in pr2)<9
# For the Euclidean KZ condition |Tn|<1 requires all |n_i|<2.
assert max(du2)<4
allv=[v for v in product(range(-2,3),repeat=3)
      if v>(0,0,0) and math.gcd(*v)==1]
Z=np.array(allv,dtype=np.int64).T

ends=[[0,72,144,216,288],list(range(-288,289,72)),[0,72,144,216,288],
      [495,504,540,576,612,648],[432,468,504,540,560]]
assert [(F(e[0],W),F(e[-1],W)) for e in ends]==[
    (0,F(1,2)),(-F(1,2),F(1,2)),(0,F(1,2)),(r0,r1),(s0,s1)]
assert all(all(x<y for x,y in zip(e,e[1:])) for e in ends)
boxes=list(product(*(list(zip(e,e[1:])) for e in ends)))
def inchart(n,p):
    return (n+max(p))**2<=2*n*n and sum(p)<=n
cubes=[t for t in product(range(-8,8),repeat=3)
       if inchart(N,[max(0,i,-1-i) for i in t])]
ijk=np.array(cubes,dtype=np.int64)
centervalid=np.array([inchart(2*N,[abs(2*i+1) for i in t]) for t in cubes])
def rot(w,x,y,z,X,Y,Z):
    w2=w*w+np.zeros_like(X)
    h=w2+X+Y+Z
    vals=[w2+X-Y-Z,2*(x*y-w*z),2*(x*z+w*y),
          2*(x*y+w*z),w2-X+Y-Z,2*(y*z-w*x),
          2*(x*z-w*y),2*(y*z+w*x),w2-X-Y+Z]
    return np.stack(vals,-1).reshape(*h.shape,3,3),h

# Actual tensor Bernstein coefficients, not point evaluations.
grid=np.array(list(product(range(3),repeat=3)),dtype=np.int64).T
axes=[]
for i,t in zip(ijk.T,grid):
    i=i[:,None]
    p=2*i+t
    q=4*(i+(t==2))*(i+(t>=1))
    axes.append((p,q))
M,H=rot(2*N,*(p for p,q in axes),*(q for p,q in axes))
assert (H>0).all()
dirs=np.array([(1,i,j) for i,j in product((-1,1),repeat=2)],dtype=np.int64)
U=D*(dirs@M)
ul=(U//H[:,:,None,None]).min(1)
uh=-((-U)//H[:,:,None,None]).min(1)
x,y,z=(2*ijk+1).T
rotmid,hm=rot(2*N,x,y,z,x*x,y*y,z*z)

def bounds(box):
    a,b,c,r,s=np.array(list(product(*box)),dtype=np.int64).T[:,:,None]
    n,m,k=V[:,None,:]
    u=W*m-a*n
    parts=[((W*n+a*m+b*k,W),(r*(W*m+c*k),W*W),(s*k,W)),
           ((n,1),(u,r),(W*W*k-W*b*n-c*u,W*s))]
    return [(np.stack([(D*t//v).min(0) for t,v in row]),
             np.stack([-((-D*t)//v).min(0) for t,v in row])) for row in parts]

def support(l,h):
    low=0;high=0
    for j in range(3):
        a,b=ul[:,:,j,None],uh[:,:,j,None]
        # For each fixed endpoint of the vector component, the sign
        # determines which rotation-coefficient endpoint is extremal.
        A,B=l[j],h[j]
        low=low+np.minimum(np.where(A>=0,a,b)*A,np.where(B>=0,a,b)*B)
        high=high+np.maximum(np.where(A>=0,b,a)*A,np.where(B>=0,b,a)*B)
    return np.maximum(-low,high).max(1)

def midpoint_shapes(box):
    a,b,c,r,s=(i+j for i,j in box)
    # Pmat/K^2 = T, Qmat/(K*r*s) = T^-transpose.
    p=np.array([[K*K,K*a,K*b],[0,K*r,r*c],[0,0,K*s]],dtype=np.int64)
    q=np.array([[K*r*s,0,0],[-K*s*a,K*K*s,0],
                [r*(a*c-K*b),-r*K*c,r*K*K]],dtype=np.int64)
    den=K**3*r*s
    assert np.array_equal(p.T@q,np.eye(3,dtype=np.int64)*den)
    kz=(s*s*K*K>=r*r*(K*K-c*c)
        and bool((((p@V)**2).sum(0)>=K**4).all()))
    return p,q,den,kz

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def certify(B):
    cols=[tuple(map(int,v)) for v in B.T.tolist()]
    gcd=math.gcd(*(a for col in cols for a in col))
    cols=[tuple(a//gcd for a in col) for col in cols]
    C=[cross(cols[i-2],cols[i-1]) for i in range(3)]
    d=dot(cols[0],C[0])
    assert d>0 and all(dot(cols[i],C[j])==d*(i==j) for i,j in product(range(3),repeat=2))
    def sv(A,U):
        witness=min(sum(map(abs,v)) for v in A)
        bds=[witness*max(map(abs,v))//d for v in U]
        best=min((sum(abs(dot(n,row)) for row in zip(*A)),n)
                 for n in product(*(range(-b,b+1) for b in bds)) if n>(0,0,0))
        return best,bds
    (p,n),bp=sv(cols,C);(q,m),bq=sv(C,cols)
    return F(p*q,d),(cols,d,p,q,n,m,bp,bq)

sha=hashlib.sha256()
counts=Counter()
scores=Counter()
tops={}
maxupper=(0,None)
def save(group,p,q,den,i,j):
    old=tops.get(group)
    if old is None or p*q*old[1]>old[0]*den:
        tops[group]=(p*q,den,i,j)

for i,b in enumerate(boxes):
    c,r,s=b[2:]
    if s[1]**2*W*W<r[0]**2*(W*W-c[1]**2):
        ids=np.full(len(cubes),65000,dtype="<u2")
    else:
        v=bounds(b)
        l,h=v[0]
        bad=np.flatnonzero((np.maximum(-l,h)**2).sum(0)<D*D)
        if len(bad):
            ids=np.full(len(cubes),65001+int(bad[0]),dtype="<u2")
        else:
            p,q=[support(*side) for side in v]
            a,t=p.argmin(1),q.argmin(1)
            rows=np.arange(len(cubes))
            up=p[rows,a]*q[rows,t]
            ok=up<=3*D**4
            ids=np.where(ok,1+13*a+t,0).astype("<u2")
            if int(up.max())>maxupper[0]:
                maxupper=int(up.max()),(i,int(up.argmax()))
            gap=np.flatnonzero(~ok)
            if len(gap):
                pm,qm,den,kz=midpoint_shapes(b)
                for js in np.array_split(gap,(len(gap)+127)//128):
                    # Rmid=rotmid/hm. Explicit int64 guard; compare products
                    # of the resulting two integer minima in Python integers.
                    lengths=[]
                    for mat in (pm,qm):
                        zz=mat@Z
                        assert 9*int(abs(rotmid[js]).max())*int(abs(zz).max())<2**63
                        lengths.append(abs(rotmid[js]@zz).sum(1).min(1))
                    for j,pv,qv in zip(map(int,js),*lengths):
                        pv,qv=int(pv),int(qv)
                        denom=den*int(hm[j])**2
                        group="in KZ and nearest chart" if kz and centervalid[j] else "overcoverage"
                        save(group,pv,qv,denom,i,j)
                        scores[(group,"total")]+=1
                        if pv*qv*100>299*denom:scores[(group,">2.99")]+=1
                        if pv*qv==3*denom:scores[(group,"=3")]+=1
                        if pv*qv>3*denom:
                            f,obj=certify(rotmid[j]@pm)
                            assert f==F(pv*qv,denom)
                            print("COUNTEREXAMPLE:",f,obj,flush=True)
                            scores[(group,">3")]+=1
    counts["KZ"]+=int((ids>=65000).sum())
    counts["direct"]+=int(((ids>0)&(ids<170)).sum())
    counts["gap"]+=int((ids==0).sum())
    sha.update(ids.tobytes())

require(sha.hexdigest()=="8b795e25a3d8b9654c10840e7df464e4b555351ce990f56d402170ffa796f707",
        "global root/order/certificate bytes differ from turn 3")
print("Coarse tree reconstructed and hash matched:",sha.hexdigest(),dict(counts))
print("Primitive pairs per side for complete midpoint enumeration:",len(allv))
print("All gap midpoint results:",dict(scores))
for group,(num,den,i,j) in tops.items():
    pm,*_=midpoint_shapes(boxes[i])
    val,obj=certify(rotmid[j]@pm)
    assert val==F(num,den)
    print("Maximum",group,"root indices",i,j,"shape endpoints /576",boxes[i],
          "chart lower /16",cubes[j],"exact product",val,"3 minus product",3-val,
          "cleared B columns, det, P,Q, minimizers and inverse bounds:",obj)
print("Worst direct interval upper bound on this tree:",F(maxupper[0],D**4),
      "at",maxupper[1],"(an enclosure, not a lattice value).")
```
