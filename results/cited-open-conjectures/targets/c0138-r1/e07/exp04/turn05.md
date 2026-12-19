```python
from math import gcd, isqrt
from itertools import combinations
import numpy as np

# If l^a | p^5-2u^5 and gcd(p,u)=1, write r=p/u mod l^a.
# In Z_l[z]/Phi_5(z), (p-u*r*z)/(p-u*r/z) = -z mod l^a.
# Its logarithm therefore vanishes mod l^a. Use the two independent
# coefficients of the anti-invariant part of the logarithm.
E=(-1,1,0,0,0)
F=(-1,0,1,1,0)
G=(1,1,0,0,0)
Hs={109:{23:(1,-1,1,0,1)},
    151:{22:(1,1,0,-1,1),25:(1,2,1,-1,0),49:(-1,2,0,-1,1),
         90:(-1,2,0,1,0),116:(1,1,2,0,0)}}
one=(1,0,0,0)

def mul(x,y,m):
    v=[0]*7
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            v[i+j]+=a*b
    v[0]+=v[5]
    v[1]+=v[6]
    return tuple((a-v[4])%m for a in v[:4])

def power(x,n,m):
    v=one
    while n:
        if n&1:
            v=mul(v,x,m)
        n//=2
        if n:
            x=mul(x,x,m)
    return v

def forms(l,r0,gs,h):
    f=next(i for i in range(1,5) if l**i%5==1)
    t=isqrt(h)+1
    zmod=l**(t+1)
    m=l**(h+t+12)
    r=r0
    prec=1
    while prec<h+t+12:
        prec=min(2*prec,h+t+12)
        mm=l**prec
        r=(r-(r**5-2)*pow(5*r**4,-1,mm))%mm
    assert (r**5-2)%m==0
    rows=[[],[]]
    for g in gs:
        terms=[g[i]*pow(r,i,m)%m for i in range(5)]
        x=tuple((a-terms[4])%m for a in terms[:4])
        z=list(power(x,(l**f-1)*l**t,m))
        z[0]=(z[0]-1)%m
        assert all(v%zmod==0 for v in z)
        v=tuple(z)
        acc=[0]*4
        n=1
        while any(v):
            k=n
            while k%l==0:
                k//=l
            div=n//k
            assert div<l**10 and all(y%div==0 for y in v)
            fac=pow(k,-1,m)*(1 if n%2 else -1)
            for i,y in enumerate(v):
                acc[i]=(acc[i]+(y//div)*fac)%m
            v=mul(v,z,m)
            n+=1
        assert (n*(t+1)-n.bit_length() >= h+t+1 or
                (n*(t+1)-(n.bit_length()+1)//2 >= h+t+1))
        assert all(x%zmod==0 for x in acc)
        rows[0].append((acc[1]//zmod)%(l**h))
        rows[1].append(((acc[2]-acc[3])//zmod)%(l**h))
    return rows

def det(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,x in enumerate(M[0]))

def red(W,U):
    shift=max(0,max(abs(x).bit_length() for r in W for x in r)-44)
    V=np.array([[float(x>>shift) for x in r] for r in W])
    i=1
    while i<4:
        _,R=np.linalg.qr(V.T)
        for j in range(i-1,-1,-1):
            t=round(R[j,i]/R[j,j])
            if t:
                V[i]-=t*V[j]
                R[:,i]-=t*R[:,j]
                W[i]=[x-t*y for x,y in zip(W[i],W[j])]
                U[i]=[x-t*y for x,y in zip(U[i],U[j])]
        if R[i,i]**2+R[i-1,i]**2 >= .8*R[i-1,i-1]**2:
            i+=1
        else:
            V[[i,i-1]]=V[[i-1,i]]
            W[i],W[i-1]=W[i-1],W[i]
            U[i],U[i-1]=U[i-1],U[i]
            i=max(i-1,1)

def cert(rows,l,h):
    m=l**h
    a,b=[[x%m for x in r] for r in rows]
    pairs=[]
    for i,j in combinations(range(4),2):
        D=a[i]*b[j]-a[j]*b[i]
        pairs.append((gcd(D,m),i,j,D))
    g,i,j,D=min(pairs)
    assert g<m
    M=m//g
    inv=pow(D//g,-1,M)
    C=[]
    for k in range(4):
        if k not in (i,j):
            x=b[j]*a[k]-a[j]*b[k]
            y=a[i]*b[k]-b[i]*a[k]
            assert x%g==y%g==0
            C.append([(-x//g*inv)%M,(-y//g*inv)%M])
    U=[[int(i==j) for j in range(4)] for i in range(4)]
    for bits in range(8,M.bit_length(),8):
        scale=1<<bits
        V=[[x*scale//M for x in r] for r in C]
        W=[r[:2]+[r[2+j]*scale+r[0]*V[0][j]+r[1]*V[1][j] for j in range(2)]
           for r in U]
        red(W,U)
    W=[r[:2]+[r[2+j]*M+r[0]*C[0][j]+r[1]*C[1][j] for j in range(2)]
       for r in U]
    red(W,U)
    assert abs(det(W))==M*M
    co=max(sum(abs(det([r[:i]+r[i+1:] for n,r in enumerate(W) if n!=j]))
               for i in range(4)) for j in range(4))
    return (M*M//co).bit_length()-1

for ell,table in Hs.items():
    for rr,H in table.items():
        for l,r in [(3,2),(ell,rr)]:
            # At a>=h+1 this supplies a necessary kernel condition.
            h=next(i for i in range(1,5000) if (l**i).bit_length()>7020)
            rows=forms(l,r,(E,F,G,H),h)
            small=next(i for i in range(1,100) if (l**i).bit_length()>52)
            e0=cert(rows,l,small)
            e1=cert(rows,l,h)
            print("support",ell,"linear prime root",rr,"local",l,
                  "(valuation cutoff h+1, lower bound 2^e on max exponent)",
                  (small+1,e0),(h+1,e1),flush=True)
```
