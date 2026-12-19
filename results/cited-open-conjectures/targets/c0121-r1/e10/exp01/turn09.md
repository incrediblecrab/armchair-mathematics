```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
from random import Random
from time import monotonic

# Move off BOTH supporting faces in the separated-mode seed pair.
# The two formerly fixed face defects are now independent variables.
L=((1,7),(2,7),(3,7),(4,6),(4,7))
R=((0,6),(1,6),(2,4),(2,6),(4,6))
E=(1,3,5)
def refl(e): return tuple(sorted((-x)%14 for x in e))
seed=L+tuple(map(refl,R))+((0,7),)
arcs=((1,13),(3,11),(5,9),(1,3),(3,5),(5,7),(11,13),(9,11),(7,9))

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def left(m,loc,k,row):
    a,b,c=m
    u,v,w=loc
    s,t,y=k
    K=s+t+y
    A,B,F,D,G=row
    g=-B-u
    i0=A-a+K
    j0=b+u+v-F-i0
    if g<0 or -D!=c+w+j0: return {}
    out={}
    for h in range(y+1):
        p=C(y,h)*C(t+y-h,g)*C(u+g,i0-h)*C(v+h,j0+h)*C(-D,G+v+h)
        if p: out[g+h]=p
    return out

# Number of choices giving P copies of X and j copies of Y in
# X^x (X+z)^t (X+Y)^y (X+Y+z)^w. The remainder are z.
@cache
def colors(x,t,y,w,P,j):
    return sum(C(y,r)*C(w,j-r)*C(t+w-j+r,P-x-y+r)
               for r in range(max(0,j-w,x+y-P),min(y,j)+1))

def right(m,loc,k,row):
    a,b,c=m
    u,v,w=loc
    s,t,y=k
    K=s+t+y
    A,B,F,D,G=row
    if D!=-F-G-v-u-A-K-w: return {}
    defect=b+u+v+F
    if defect<0: return {}
    out=Counter()
    # H=(D'+E')/C', X=(1+A'/D')/B', Y=A'/E'.
    # d0,d1 count A'/D' selections in the two vertex-3 factors
    # HX+A'/D' and H(X+z)+A'/D'. e,f count non-H selections
    # from (H+B')^u(H+1)^v. ell counts C'/D' selections from Y(1+C'/D').
    for d0 in range(min(b-t,defect)+1):
        for d1 in range(min(t,defect-d0)+1):
            d=d0+d1
            base=C(b-t,d0)*C(t,d1)
            for e in range(min(u,defect-d)+1):
                for f in range(min(v,defect-d-e)+1):
                    N=b+u+v-d-e-f
                    ell=F+N
                    pr=base*C(u,e)*C(v,f)
                    for j in range(max(ell,-G-v),min(c+w,N-G-v,A+K+w-d)+1):
                        ta=A+K+w-d-j
                        wt=pr*C(j,ell)*C(N,G+v+j)
                        z0=b+c+w-d-j+B-e
                        cnt=0
                        for P in range(max(ta,e-B,b-t-d0),min(b+c+w-d-j,s+e-B)+1):
                            cnt+=C(s,B-e+P)*C(P,ta)*colors(b-t-d0,t-d1,c-y,y+w,P,j)
                        if cnt: out[z0]+=wt*cnt
    return dict(out)

# Independent Ptolemy expansion for each allocation in both octagons.
def explicit(T,m,loc,isleft):
    rad=128
    U=tuple(rad**i for i in range(6))
    def mul(P,Q):
        H=Counter()
        for x,a in P.items():
            for y,b in Q.items(): H[x+y]+=a*b
        return H
    @cache
    def arc(a,b):
        if b==a+1: return {0:1}
        if (a,b) in T+((0,7),): return {U[(T+((0,7),)).index((a,b))]:1}
        t,i,j=next((t,i,j) for t,(i,j) in enumerate(T) if a<i<b<j or i<a<j<b)
        i,j,h,l=sorted((a,b,i,j))
        H=mul(arc(i,j),arc(h,l))+mul(arc(i,l),arc(j,h))
        return {x-U[t]:c for x,c in H.items()}
    @cache
    def pw(a,b,n): return mul(arc(a,b),pw(a,b,n-1)) if n else {0:1}
    H={0:1}
    for i,n in zip(E,loc): H=mul(H,pw(i,i+2,n))
    opts=[[mul(pw(0,i,h),pw(i,7,n-h)) for h in range(n+1)] for i,n in zip(E,m)]
    ans=defaultdict(dict)
    for k in product(*(range(n+1) for n in m)):
        P=H
        for opt,n,t in zip(opts,m,k): P=mul(P,opt[t if isleft else n-t])
        for x,c in P.items():
            dec=[]
            for _ in range(5):
                d=(x+64)%128-64
                x=(x-d)//128
                dec.append(d)
            ans[tuple(dec)].setdefault(k,{})[x]=c
    return ans

for m,loc in [((1,1,1),(1,1,1)),((1,2,2),(1,0,2)),((2,1,1),(2,1,0))]:
    for T,half in ((L,left),(R,right)):
        H=explicit(T,m,loc,T==L)
        N=0
        for r,ks in H.items():
            for k in product(*(range(n+1) for n in m)):
                assert half(m,loc,k,r)==ks.get(k,{}),(m,loc,T,k,r,half(m,loc,k,r),ks.get(k))
                N+=1
        print("Ptolemy verified",m,loc,"L" if T==L else "R",
              len(H),"off-z settings,",N,"allocation rows",flush=True)

rng=Random(9741309)
def sample(m,l,r,k):
    a,b,c=m
    s,t,y=k
    K=sum(k)
    draw=lambda n:rng.randrange(n+1)
    u,v,w=l
    h=draw(y)
    g=draw(t+y-h)
    i=draw(u+g)
    j=draw(v+h)
    p=c+w-h+j
    alpha=(a-K+h+i,-u-g,b+u+v-i-j,-p,draw(p)-v-h)
    u,v,w=r
    d0,d1,e,f=map(draw,(b-t,t,u,v))
    d=d0+d1
    N=b-d+u-e+v-f
    r1,r2=draw(c-y),draw(y+w)
    j=r1+r2
    ell=draw(j)
    P=b-t-d0+c-y-r1+draw(t-d1+y+w-r2)
    ta,te,iz=draw(P),draw(N),draw(s)
    beta=(d+j+ta-K-w,e+iz-P,ell-N,N-te-d-u-ta-ell,te-v-j)
    return alpha,beta,g,d+e+f+ell

def joined(m,l,r,K,alpha,beta):
    a,b,c=m
    row=Counter()
    modes=[]
    for y in range(max(0,K-a-b),min(c,K)+1):
        for t in range(max(0,K-y-a),min(b,K-y)+1):
            s=K-y-t
            k=(s,t,y)
            P=left(m,l,k,alpha)
            if not P: continue
            Q=right(m,r,k,beta)
            if not Q: continue
            sub=Counter()
            for h,x in P.items():
                for j,v in Q.items(): sub[h+j-a-b-c]+=x*v
            wt=C(a,s)*C(b,t)*C(c,y)
            for j,v in sub.items(): row[j]+=v*wt
            top=max(sub.values())
            peaks=[j for j,v in sub.items() if v==top]
            modes.append((min(peaks),max(peaks),k))
    return row,modes

start=monotonic()
stats=Counter()
weakest=separated=None
for run in range(16000):
    m=tuple(rng.randint(2,9) for _ in E)
    l=tuple(rng.randint(1,5) for _ in E)
    r=tuple(rng.randint(1,5) for _ in E)
    if len(set(m))==1: continue
    k=tuple(rng.randint(0,n) for n in m)
    alpha,beta,g,delta=sample(m,l,r,k)
    if not g or not delta: continue
    H,modes=joined(m,l,r,sum(k),alpha,beta)
    assert H and any(v==k for _,_,v in modes)
    q0=min(H)
    row=tuple(H[q] for q in range(q0,max(H)+1))
    stats['rows']+=1
    stats['mixed']+=len(modes)>1
    stats['triples']+=max(0,len(row)-2)
    stats['longest']=max(stats['longest'],len(row))
    gap=max(0,max(i for i,j,k in modes)-min(j for i,j,k in modes))
    stats['split modes']+=gap>0
    if 0 in row or any(y*y<x*z for x,y,z in zip(row,row[1:],row[2:])):
        print("CANDIDATE",seed,arcs,m+l+r,alpha+beta,q0,row,flush=True)
        break
    if gap and (separated is None or gap>separated[0]):
        separated=(gap,m,l,r,alpha,beta,q0,row,
                   max(modes,key=lambda v:v[0]),min(modes,key=lambda v:v[1]))
    for i,(x,y,z) in enumerate(zip(row,row[1:],row[2:]),1):
        if weakest is None or y*y*weakest[1]<x*z*weakest[0]:
            weakest=(y*y,x*z,m,l,r,alpha,beta,q0+i,(x,y,z),len(modes),g,delta)
    if run%30==0 and monotonic()-start>140: break
print("strictly off both selected faces",dict(stats),flush=True)
if weakest:
    print("minimum exact ratio and data",Fraction(*weakest[:2]),weakest[2:],flush=True)
print("largest separated-mode example",separated,flush=True)
print("seconds",round(monotonic()-start,1))
```
