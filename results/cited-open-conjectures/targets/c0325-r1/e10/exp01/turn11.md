```python
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

# Independent exact minimizer in the actual weight coordinates x=w_p, y=w_R.
# At a crossing with k>=2 majority lines of weight u and one line of
# weight v, the summand is 4*k*u*v + max(0,k*u-v)^2. At an ordinary
# crossing it is just 4*u*v. Every cross-block pair occurs exactly once.
def minimize(a,b,hist):
    p=(F(0),F(1),F(0)); r=(F(0),F(0),F(1))
    u=(F(3,b),F(-1,b),F(-a,b))
    weights=(p,r,u)
    def lin(*terms):
        return tuple(sum(c*f[i] for c,f in terms) for i in range(3))
    def ev(f,z): return f[0]+f[1]*z[0]+f[2]*z[1]
    def mult(f,g):
        c,x,y=f;d,v,w=g
        return (c*d,c*v+d*x,c*w+d*y,x*v,x*w+y*v,y*w)
    def val(M,z):
        x,y=z
        return sum(k*v for k,v in zip(M,(1,x,y,x*x,x*y,y*y)))
    def clip(P,f):
        if not P:return []
        out=[]
        for z,t in zip(P,P[1:]+P[:1]):
            l,m=ev(f,z),ev(f,t)
            if l>=0:out.append(z)
            if l*m<0:
                out.append(tuple((l*j-m*i)/(l-m) for i,j in zip(z,t)))
        return out
    def neg(f):return tuple(-t for t in f)
    P=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    unit=(F(1),F(0),F(0))
    for f in weights:
        P=clip(clip(P,f),lin((1,unit),(-1,f)))
    hinges=[]
    for z,ct in hist.items():
        if not ct:continue
        P=clip(P,lin((2,unit),*((-k,f) for k,f in zip(z,weights))))
        if max(z)>=2:
            k=max(z)
            hinges.append((ct,lin((k,weights[z.index(k)]),(-1,weights[z.index(1)]))))
    cells=[P]
    for _,h in hinges:
        new=[]
        for P in cells:
            vals=[ev(h,z) for z in P]
            if min(vals)<0<max(vals):new.extend((clip(P,h),clip(P,neg(h))))
            else:new.append(P)
        cells=new
    base=[4*(a*i+b*j+a*b*k) for i,j,k in zip(mult(p,r),mult(p,u),mult(r,u))]
    best=None
    for P in cells:
        mid=tuple(sum(v)/len(P) for v in zip(*P))
        M=base.copy()
        for ct,h in hinges:
            if ev(h,mid)>0:M=[m+ct*k for m,k in zip(M,mult(h,h))]
        C,L,N,A,B,D=M
        cand=P.copy()
        for z,t in zip(P,P[1:]+P[:1]):
            x,y=z;dx,dy=t[0]-x,t[1]-y
            H=A*dx*dx+B*dx*dy+D*dy*dy
            slope=(L+2*A*x+B*y)*dx+(N+B*x+2*D*y)*dy
            if H>0 and 0<-slope<2*H:
                s=-slope/(2*H)
                cand.append((x+s*dx,y+s*dy))
        det=4*A*D-B*B
        if A>0 and det>0:
            x,y=(B*N-2*D*L)/det,(B*L-2*A*N)/det
            if all((t[0]-z[0])*(y-z[1])-(t[1]-z[1])*(x-z[0])>=0
                   for z,t in zip(P,P[1:]+P[:1])):
                cand.append((x,y))
        z=min(cand,key=lambda z:val(M,z))
        entry=(val(M,z),tuple(ev(f,z) for f in weights))
        if best is None or entry<best:best=entry
    value,w=best
    direct=0
    for z,ct in hist.items():
        if not ct:continue
        s=sum(k*v for k,v in zip(z,w));m=max(v for k,v in zip(z,w) if k)
        assert s<=2
        direct+=ct*(s*s-max(0,2*m-s)**2)
    assert direct==value and w[0]+a*w[1]+b*w[2]==3
    return len(cells),str(value),tuple(map(str,w))

def profile(a,b,p,o,q,v):
    H=Counter()
    for k in p:H[1,k,0]+=1
    for k in q:H[1,0,k]+=1
    for k in o:H[0,k,1]+=1
    for k in v:H[0,1,k]+=1
    H[0,1,1]=a*b-sum(o)-sum(v)
    return H

control=profile(8,11,(6,2),(2,)*12,(5,4,1,1),(4,)*2+(3,)*6+(2,)*9)
print("independent minimizer, strict BMY exclusion:",minimize(8,11,control),flush=True)
assert minimize(8,11,control)[1]=="1413/119"
control=profile(9,10,(7,2),(2,)*14,(7,3),(2,)*21)
print("independent minimizer, two-column survivor:",minimize(9,10,control),flush=True)
assert minimize(9,10,control)[1]=="962/79"

models=[
(791,(4,3,2,1,1),[(1,7),(9,5),(4,10),(5,2),(8,3),(0,6)],
 [((0,5),2),((0,6),0),((0,8),7),((1,4),4),((1,9),7),((2,7),1),((3,4),1),((3,10),5),
  ((1,5,7),5),((2,4,8),5),((2,5,10),4),((2,6,9),2),((3,6,7),6),
  ((1,6,8,10),1),((3,5,8,9),0),((0,4,7,9,10),3)]),
(874,(4,3,1,1,1,1),[(7,2),(8,9),(3,10),(0,5),(4,1),(6,3)],
 [((0,5),1),((0,6),7),((0,10),4),((1,4),1),((2,4),5),((2,7),3),((3,4),3),((3,9),4),((4,10),0),
  ((1,5,7),5),((1,6,9),0),((1,8,10),3),((2,6,8),4),((3,5,8),0),
  ((2,5,9,10),6),((3,6,7,10),1),((0,4,7,8,9),2)])]

# Check every restriction of these two specific abstract covers, not just
# expectations over subsets. Use raw Melchior only in rank 3 and
# Hirzebruch only if there are no lines of size N,N-1,N-2.
pc=np.fromiter((k.bit_count() for k in range(1<<20)),dtype=np.int8,count=1<<20)
scM=np.array([0,0]+[3-k for k in range(2,21)],dtype=np.int16)
scH=np.array([0,0,4,3]+[4*(4-k) for k in range(4,21)],dtype=np.int16)
sub=np.arange(1<<20,dtype=np.int32)
for j,q,owners,blue in models:
    L=[]
    for start,part in ((0,(6,2)),(8,q)):
        for h in part:
            L.append({19,*range(start,start+h)});start+=h
    L.extend({i,r,8+k} for i,o in enumerate(owners) for r,k in zip((6,7),o))
    L.extend({i,*(8+k for k in group)} for group,i in blue)
    for i in range(8):
        for k in range(8,19):
            if not any({i,k}<=s for s in L):L.append({i,k})
    assert len({pair for s in L for pair in combinations(sorted(s),2)})==sum(comb(len(s),2) for s in L)==190
    H=Counter((int(19 in s),sum(i<8 for i in s),sum(8<=i<19 for i in s)) for s in L)
    assert all(1 in z and z.count(0)==1 for z in H)
    assert H==profile(8,11,(6,2),(2,)*12,q,[len(g) for g,i in blue])
    print("explicit all-unsafe abstract cover",j,"cells / BMY minimum / attaining weights",minimize(8,11,H),flush=True)
    sm=np.zeros(len(sub),np.int16)
    sh=np.zeros_like(sm);maxsize=np.zeros_like(pc)
    for s in L:
        ks=pc[sub&sum(1<<i for i in s)]
        sm+=scM[ks];sh+=scH[ks];np.maximum(maxsize,ks,out=maxsize)
    for kind,bad,score in (("Melchior",(pc>=3)&(maxsize<pc)&(sm<3),sm),
                           ("Hirzebruch",(pc>=6)&(maxsize<=pc-3)&(sh<4*pc),sh)):
        fail=sub[bad];print(kind,"violating restrictions",len(fail),end="; ")
        if len(fail):
            t=int(fail[np.argmin(pc[fail])])
            selected={i for i in range(20) if t>>i&1}
            counts=Counter(len(s&selected) for s in L if len(s&selected)>=2)
            print("smallest certificate",sorted(selected),"multiplicities",dict(sorted(counts.items())),
                  "score",int(score[t]),flush=True)
        else:print("none",flush=True)
```
