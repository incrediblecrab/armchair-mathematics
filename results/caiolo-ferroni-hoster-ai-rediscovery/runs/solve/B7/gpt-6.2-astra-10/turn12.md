```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np
from sympy import Poly, symbols
x=symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Upper-flat type tables. Generalized cones restrict the vertex as well:
# take all projective lifts of base points and only selected vertex points.
def base(k,r,v):
    C=[]
    for i in range(r+1):
        D={}
        for j in range(i+1,r+1):
            if k=='P':D[j]=Q(r-i,j-i,v)
            elif k=='A':
                D[j]=Q(r-i,j-i,v) if i else v**(r-j)*Q(r-1,j-1,v)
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
    # A is the base; vertex B embeds in PG(k-1,q).
    ids={(i,w):len(B)+(i-1)*(k+1)+w for i in range(1,len(A)) for w in range(k+1)}
    C=[]
    for w,D in B:
        E=D.copy()
        for j,m in A[0][1].items():
            for u in range(w,k+1):
                E[ids[j,u]]=m*Q(k-w,u-w,q)*q**((k-u)*A[j][0])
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
    if d<2:return True,1.
    z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr)
        ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
rng=random.Random(826405)
def geom(d,emax):
    k=rng.choice('PPAAU');e=rng.choice([z for z in [1,2,4,8,16] if z<=emax])
    v=2**e
    if k=='U':
        v=rng.randint(d,max(d,min(v+1,10000))) if v>=d or d<=2 else d
    return (k,d,v),base(k,d,v),e
print('two constructions of PG(4,4):',calc(base('P',5,4))==calc(cone(base('P',3,4),base('P',2,4),2,4)))
best=(1,None);ntest=0
for _ in range(3000):
    u,A,e=geom(rng.randint(1,7),8);desc=[u]
    for j in range(rng.randint(1,4)):
        op=rng.choice('VVCPS')
        if len(A)>135 or A[-1][0]>=15 or op=='P':
            r=rng.randint(3,max(3,A[-1][0]-1));A=trunc(A,r);desc.append(('T',r))
        else:
            d=rng.randint(1,5); u,B,b=geom(d,8)
            e=max(e,b);e=rng.choice([z for z in [1,2,4,8,16] if z>=e]);q=2**e
            if op=='S':A=prod(A,B);desc.append(('S',u))
            elif op=='C':A=cone(B,A,A[-1][0],q);desc.append(('flip',u,q))
            else:
                k=d+rng.choice([0,0,1,2]);A=cone(A,B,k,q);desc.append(('lift',u,k,q))
    if A[-1][0]<5:continue
    h,g=calc(A);ok,gap=test(g);ntest+=1
    if not ok:print("CANDIDATE",desc,h,g);break
    if gap<best[0]:best=(gap,(desc,g))
else:print(ntest,"passed; closest:",best)
```

