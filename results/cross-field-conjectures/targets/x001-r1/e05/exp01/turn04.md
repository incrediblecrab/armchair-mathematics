```python
from itertools import product, permutations
from fractions import Fraction as F
from math import isqrt, lcm
from functools import lru_cache
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

tail = list(product((-1,1), repeat=2))
def canon(h):
    return h if next(x for x in h if x)>0 else tuple(-x for x in h)
def orb(h):
    return {canon((h[0],y*h[1],*(h[2+tail.index((i*y,j*z))] for i,j in tail))) for y,z in tail}

raw = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(permutations(map(int,typ))):
        ix = [i for i in range(6) if v[i]]
        for signs in product((-1,1),repeat=len(ix)-1):
            h=list(v)
            for i,z in zip(ix[1:],signs):
                h[i]*=z
            raw.add(tuple(h))
R=sorted({min(orb(h)) for h in raw})
S=sorted({min(orb((1,)+s)) for s in product((-1,1),repeat=5)})
A4=np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orb(t))//len(orb(t))
              for t in S] for h in R], dtype=np.int64)
assert (len(raw),len(R),len(S))==(3254,848,10)
def feat(h):
    return (h[0],h[1],sum(h[2:]),sum(i*x for x,(i,j) in zip(h[2:],tail)),
            sum(j*x for x,(i,j) in zip(h[2:],tail)))
I,J,P,Q,T=np.array(list(map(feat,R)),dtype=np.int64).T
special={}
for i,h in enumerate(R):
    if abs(I[i])==abs(J[i])==1 and not any(h[2:]):
        special[i]=(1,0)
    elif not I[i] and not J[i] and sum(map(bool,h[2:4]))==sum(map(bool,h[4:]))==1 and max(map(abs,h))==1:
        special[i]=(0,2) if P[i] else (2,-2)
    elif not I[i] and not J[i] and all(abs(x)==1 for x in h[2:]) and max(abs(P[i]),abs(Q[i]))==4:
        special[i]=(0,4) if P[i] else (4,-4)
assert len(special)==7
other=np.array([i for i in range(len(R)) if i not in special])
E=np.vstack(([4]*10,A4[list(special)]))
k,v=np.array([(1,0)]+list(special.values())).T
Aub=np.c_[-A4[other]/4,np.ones(len(other))]
Aeq=np.c_[E/4,np.zeros(len(E))]
D=10000
def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)
def cs(p): return (1-p*p)/(1+p*p),2*p/(1+p*p)

@lru_cache(maxsize=256)
def basis(zeros):
    mat=sp.Matrix(E.tolist()+[[int(j==i) for j in range(10)] for i in zeros])
    rows=list(mat.T.rref()[1]); piv=list(mat.rref()[1])
    free=[j for j in range(10) if j not in piv]
    return np.array(mat.tolist(),dtype=int),rows,piv,free,mat.extract(rows,piv).inv()

def endpoint(qnum,bup):
    q=F(qnum,D)
    rhs=[F(int(x))+int(y)*q for x,y in zip(k,v)]
    r=linprog([0]*10+[-1],A_ub=Aub,b_ub=-bup/D,A_eq=Aeq,b_eq=list(map(float,rhs)),
              bounds=[(0,None)]*10+[(None,None)],method="highs-ds")
    if not r.success:
        if r.status==2:
            return None
        raise RuntimeError(r.message)
    if r.x[-1]<-1e-8:
        return None
    zeros=tuple(int(i) for i in np.flatnonzero(r.x[:10]<1e-10))
    mat,rows,piv,free,inv=basis(zeros)
    rhs=[4*x for x in rhs]+[F(0)]*len(zeros)
    for den in (100,1000,10000,10**6,10**8):
        pp=[F(round(x*den),den) for x in r.x[:10]]
        values=inv*sp.Matrix([rhs[i]-sum(int(mat[i,j])*pp[j] for j in free) for i in rows])
        for j,x in zip(piv,values):
            pp[j]=F(x)
        if min(pp)<0 or any(sum(int(x)*y for x,y in zip(row,pp))!=z for row,z in zip(mat,rhs)):
            continue
        nd=lcm(*(x.denominator for x in pp))
        mass=[int(x*nd) for x in pp]
        assert sum(mass)==nd
        # Python integers: no overflow even if rational reconstruction has a large denominator.
        dm=A4[other]@np.array(mass,dtype=object)
        slack=min(int(z)*D-4*nd*int(w) for z,w in zip(dm,bup))
        if slack>=0:
            return (str(q),nd,mass,str(F(slack,4*nd*D)))
    return None

def cell(bounds,t):
    p0,p1,r0,r1=bounds
    au,bl=cs(p0); al,bu=cs(p1)
    xu,yl=cs(r0); xl,yu=cs(r1)
    # Actual planar lengths are sqrt(1-c^2), sqrt(1-d3^2).
    # In particular X=a*d1 and Y=b*d2 are both >= 3*C/4 for C=c*d3.
    if min(al*xl,bl*yl)*(1-t*t)**2 < 3*t*t/4:
        return None
    amin,amax=floor(D*(1-t*t)*al),ceil(D*au)
    bmin,bmax=floor(D*(1-t*t)*bl),ceil(D*bu)
    ia=np.maximum(abs(D*I+amin*P),abs(D*I+amax*P))**2
    jb=np.maximum(abs(D*J+bmin*Q),abs(D*J+bmax*Q))**2
    w0,w1=floor(D*xl*xl),ceil(D*xu*xu)
    # Bound squared norm * D^3. Optimize over the normalized planar d1^2
    # at interval endpoints, rather than overestimating both planar weights.
    n3=np.maximum(w0*ia+(D-w0)*jb,w1*ia+(D-w1)*jb)+D*(ceil(D*t*t)*T)**2
    assert max(map(int,ia))+max(map(int,jb))+(ceil(D*t*t)*max(map(abs,T)))**2<10**13
    bup=np.array([1+isqrt((int(z)-1)//D) if z else 0 for z in n3[other]])
    assert np.all(D*bup**2>=n3[other])
    # Need q>=X+C/2 and 1-q>=Y+C/2; X+Y+C<=1 by Cauchy.
    # These conditions imply all six non-axis special bounds, since
    # (X+C/2)^2 >= X^2+C^2 when X>=3*C/4, and likewise for Y.
    left=floor(D*(1-bu*yu-t*t/2))
    right=ceil(D*(au*xu+t*t/2))
    qq=[(left+right)//2] if right<=left else [left,right]
    ans=[]
    for qnum in qq:
        result=endpoint(qnum,bup)
        if result is None:
            return None
        ans.append(result)
    return ans

root=(F(1,4),F(1,2),F(1,4),F(1,2))
for t in (F(1,16),F(1,8)):
    queue=[(0,root)]
    good=Counter()
    examples=[]
    failed=[]
    while queue:
        depth,box=queue.pop()
        out=cell(box,t)
        if out is not None:
            good[depth]+=1
            if len(examples)<2 or depth<min(x[0] for x in examples):
                examples.append((depth,tuple(map(str,box)),out))
            continue
        if depth==4:
            failed.append(box)
            continue
        p,P1,r,R1=box
        pm,rm=(p+P1)/2,(r+R1)/2
        queue.extend((depth+1,(a,b,c,d)) for a,b in [(p,pm),(pm,P1)] for c,d in [(r,rm),(rm,R1)])
    covered=sum(F(n,4**i) for i,n in good.items())
    assert covered+F(len(failed),4**4)==1
    print("0<=c,d3<=",t,"independently; p,r in [1/4,1/2] independently;",
          "exact certified area fraction",covered,"cell counts by depth",dict(good),
          "uncovered finest cells",len(failed),"examples",examples[:2],flush=True)
    if failed:
        print("first unresolved box:",tuple(map(str,failed[0])),flush=True)
```
