```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols
x=symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Upper interval counts, also for cones whose vertex is sparse.
def base(k,r,v):
    C=[]
    for i in range(r+1):
        D={}
        for j in range(i+1,r+1):
            if k=='P':D[j]=Q(r-i,j-i,v)
            elif k=='A':D[j]=Q(r-i,j-i,v) if i else v**(r-j)*Q(r-1,j-1,v)
            else:D[j]=comb(v-i,j-i) if j<r else 1
        C.append((i,D))
    return C
def prod(A,B):
    C=[]
    for i,(r,D) in enumerate(A):
        for j,(s,E) in enumerate(B):
            C.append((r+s,{u*len(B)+v:a*b for u,a in (D|{i:1}).items() for v,b in (E|{j:1}).items() if (u,v)!=(i,j)}))
    return C
def trunc(A,r):
    if r>=A[-1][0]:return A
    I=[i for i,(s,_) in enumerate(A) if s<r]+[len(A)-1]
    ids={i:j for j,i in enumerate(I)}
    return [(min(A[i][0],r), {ids[k]:v for k,v in A[i][1].items() if k in ids}) for i in I]
def cone(A,B,k,q):
    ids={(i,w):len(B)+(i-1)*(k+1)+w for i in range(1,len(A)) for w in range(k+1)}
    C=[]
    for w,D in B:
        E=D.copy()
        for j,m in A[0][1].items():
            for u in range(w,k+1):E[ids[j,u]]=m*Q(k-w,u-w,q)*q**((k-u)*A[j][0])
        C.append((w,E))
    for i,(s,D) in enumerate(A[1:],1):
        for w in range(k+1):
            E={}
            for j,m in (D|{i:1}).items():
                for u in range(w,k+1):
                    if (i,w)!=(j,u):E[ids[j,u]]=m*Q(k-w,u-w,q)*q**((k-u)*(A[j][0]-s))
            C.append((s+w,E))
    return C
def calc(A):
    r=A[-1][0];hs=[None]*len(A)
    for i in reversed(range(len(A))):
        s,D=A[i];e=r-s
        if not e:hs[i]=[1];continue
        h=[0]*(e+2);h[e]=(-1)**e;h[e+1]=-h[e]
        for j,m in D.items():
            d=A[j][0]-s;m*=(-1)**(d+1)
            for k,c in enumerate(hs[j]):
                z=m*c;h[k]+=z;h[k+d+1]-=z
        for j in range(e+1):h[j+1]+=h[j]
        assert h[e:]==[0,0]
        hs[i]=h[:e]
    h=hs[0];d=r-1;p=h[:];g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p) and min(g)>0
    return h,g
def test(g):
    d=len(g)-1
    scl=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*scl) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(scl) for v in rr);ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
# Blend the compressed flag tables with freely added points. Avoid forming
# the whole product: contractions of the result are free extensions/truncations
# of contractions of A. The variable u counts generic points already used.
def free(A,r,N):
    top=len(A)-1
    I=[(i,u) for i,(s,_) in enumerate(A) for u in range(min(r-s,N+1))]+[(top,N+1)]
    ids={t:k for k,t in enumerate(I)}
    C=[]
    for i,u in I[:-1]:
        s,D=A[i];E={len(I)-1:1}
        for j,m in (D|{i:1}).items():
            for v in range(u,min(r-A[j][0],N+1)):
                if (i,u)!=(j,v):E[ids[j,v]]=m*comb(N-u,v-u)
        C.append((s+u,E))
    return C+[(r,{})]
rng=random.Random(938424);best=(1,None);checks=0
for t in range(700):
    q=rng.choice([16,256,2**16])
    def smalldiv(q):return rng.choice([n for n in (2,4,16,256,2**16) if n<=q])
    if t<15 or rng.random()<.30:
        desc=[('U',2,min(q+1,161)),('A',1,2,2),('A',4,smalldiv(q),6)]
        A=cone(base('U',2,min(q+1,161)),base('P',1,2),2,q)
        A=cone(A,base('A',4,desc[-1][2]),6,q)
        A=trunc(A,8);desc+=['truncate8',('P',5,2,5)]
        A=cone(A,base('P',5,2),5,q)
    else:
        d=rng.randint(2,5);s=smalldiv(q);desc=[('P',d,s)]
        A=base('P',d,s)
        for k in range(rng.choice([1,2,2,3])):
            s=smalldiv(q);d=rng.randint(1,5);delta=rng.randint(d,d+2)
            v=rng.choice('PPAAU');n=s if v!='U' else rng.randint(d,max(d,s+1))
            desc.append((v,d,n,delta));A=cone(A,base(v,d,n),delta,q)
            if A[-1][0]>13 or len(A)>150:break
    R=A[-1][0]
    if R<5:continue
    for p in ([0,1,2,3,7,32,q//2,q,q**2] if t<15 else [0,rng.choice([1,2,8,q//4,q,3*q,q**2])]):
        r=rng.randint(max(5,R-2),R) if t>=15 else R
        h,g=calc(free(A,r,p));ok,gap=test(g);checks+=1
        if not ok:
            print("HIT: q, construction, final rank, generic points",q,desc,r,p,h,g,flush=True)
            raise SystemExit
        if gap<best[0]:best=(gap,(q,desc,r,p))
print(checks,"exact checks for generic point perturbations of cones; closest",best)
```
