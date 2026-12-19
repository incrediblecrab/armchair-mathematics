```python
from math import prod
from collections import Counter
import numpy as np

cases = [
    ((0,1,2,19,30,38),13), ((0,1,6,12,50,56),17),
    ((0,2,16,33,35,56),13), ((0,2,29,43,44,52),17),
    ((0,3,14,29,31,43),19), ((0,5,10,33,34,44),19),
]

def admissible(s,p):
    qr={i*i%p for i in range(1,p)}
    return len({x%p for x in s})==6 and all(
        {(z-x)%p in qr for x in s if (z-x)%p}=={True,False} for z in range(p))

def audit(s,p,limit=115):
    # Work to p^3, one digit more than needed. Do not silently drop a
    # divisor when its interpolation denominator B meets U in the special fiber.
    M=p**3
    L=prod(-x for x in s[1:])
    def conv(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        return [v%M for v in c]
    f=[1]
    for x in s[1:]:f=conv(f,[(-L//x)%M,1])
    y=[L*L%M]; inv2y=pow(2*y[0],-1,M)
    for k in range(1,limit+1):
        y.append(((f[k] if k<len(f) else 0)-sum(y[i]*y[k-i] for i in range(1,k)))*inv2y%M)
    def peval(v,x,mod):
        a=0
        for z in reversed(v):a=(a*x+z)%mod
        return a
    stats=Counter()
    def chart(n):
        m,odd=divmod(n,2);dim=m-1;low=m+1+odd
        A=np.array([[y[j-h] for h in range(dim)]+[
            -y[j-dim] if odd else int(j==low)] for j in range(low,n)],dtype=np.int64)%M
        for h in range(dim):
            piv=np.flatnonzero(A[h:,h]%p)
            if not len(piv):stats["singular Pade system"]+=1;return
            j=h+int(piv[0])
            if j!=h:A[[h,j]]=A[[j,h]]
            A[h]=A[h]*pow(int(A[h,h]),-1,M)%M
            col=A[:,h].copy();col[h]=0
            A=(A-col[:,None]*A[h])%M
        B=list(map(int,A[:,-1])) if dim else []
        if odd:B.append(1)
        if not B:return
        def coeff(j):return sum(b*y[j-i] for i,b in enumerate(B) if i<=j)%M
        a=[coeff(j) for j in range(m+2)]
        if not odd:assert a[-1]==1
        assert all(coeff(j)==0 for j in range(len(a),n))
        aa=conv(a,a);fb=conv(f,conv(B,B))
        norm=[((aa[i] if i<len(aa) else 0)-(fb[i] if i<len(fb) else 0))%M
              for i in range(max(len(aa),len(fb)))]
        assert len(norm)==n+3 and not any(norm[:n]) and norm[-1]%p
        invlead=pow(norm[-1],-1,M)
        u,w=(x*invlead%M for x in norm[n:n+2])
        if (w*w-4*u)%p==0:stats["repeated U root"]+=1;return
        def rem(v):
            a=b=0
            for z in reversed(v):a,b=(z-u*b)%M,(a-w*b)%M
            return a,b
        def inv(v):
            a,b=v
            det=(a*(a-w*b)+u*b*b)%M
            if det%p==0:return
            z=pow(det,-1,M);return (a-w*b)*z%M,-b*z%M
        def mul(v,t):
            a,b=v;c,d=t
            return (a*c-u*b*d)%M,(a*d+b*c-w*b*d)%M
        ar,br=rem(a),rem(B)
        bi=inv(br)
        special=bi is None
        if not special:
            V=tuple(-x%M for x in mul(ar,bi))
        else:
            # Norm(A-BY) = unit * X^n * U. A common reduced root of
            # A and B must be 0, since U is squarefree mod p.
            assert u%p==0 and w%p and a[0]%p==B[0]%p==0
            alpha=-w%p
            assert peval(B,alpha,p)
            # At -P the function has a zero because X divides both A,B.
            # Exactly one residual zero lies over 0. Its hyperelliptic
            # conjugate, occurring in nD, therefore has ordinate +Y(P).
            v0=y[0]%p
            val=-peval(a,alpha,p)*pow(peval(B,alpha,p),-1,p)%p
            V=(v0,(val-v0)*pow(alpha,-1,p)%p)
            F=rem(f)
            if inv(V) is None:stats["Weierstrass support"]+=1;return
            for precision in (p,p*p):
                VV=mul(V,V)
                error=tuple((a-b)%M for a,b in zip(F,VV))
                assert all(x%precision==0 for x in error)
                correction=mul(error,inv(tuple(2*z for z in V)))
                V=tuple((a+b)%M for a,b in zip(V,correction))
        assert mul(V,V)==rem(f)
        assert tuple((a+b)%M for a,b in zip(ar,mul(br,V)))==(0,0)
        iv=inv(tuple(2*z for z in V))
        if iv is None:stats["Weierstrass support"]+=1;return
        stats["recovered common-factor chart" if special else "ordinary chart"]+=1
        return u,w,*V,*iv,special

    seen={}
    for i in range(3,limit+1):
        D=chart(i)
        if D is None:continue
        u,w,a,b,c,h,special=D
        for sign in (1,-1):
            n=i*sign
            v=(sign*a%M,sign*b%M)
            key=tuple(x%p for x in (u,w,*v))
            if key not in seen:
                seen[key]=(n,u,w,v,special);continue
            j,u0,w0,v0,prevspecial=seen[key]
            du=(u-u0)//p;dw=(w-w0)//p
            t0=du*c-u*dw*h;t1=du*h+dw*c-w*dw*h
            I=-sign*t1%p;J=-sign*(t0-w*t1)%p
            if J:
                return (j,n,tuple(x%(p*p) for x in (u0,w0,*v0)),
                        tuple(x%(p*p) for x in (u,w,*v)),I,J,
                        (prevspecial,special)),dict(stats)
    return None,dict(stats)

control,_=audit((0,1,2,29,52,53),19)
assert control[:6]==(-21,23,(3,354,230,40),(41,145,40,21),18,18)
ok=[]
for s,p in cases:
    assert admissible(s,p)
    D,stats=audit(s,p)
    print("Original-prime replay",s,p,"(m,n,U/V charts mod p²,I/p,J/p,common-factor flags)",
          D,"chart counts",stats,flush=True)
    if D is None:
        for q in (7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73):
            if q==p or not admissible(s,q):continue
            D,_=audit(s,q,160)
            if D:
                p=q;print("Replacement prime and certificate",s,p,D,flush=True);break
    if D:ok.append((s,p,D[0],D[1],D[4],D[5]))
print("Resolved",len(ok),"of six independent-replay exceptions:",ok,flush=True)
```
