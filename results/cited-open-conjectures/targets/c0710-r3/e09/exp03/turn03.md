```python
from math import gcd, isqrt, prod

p = 17
M = p
class Nonunit(Exception): pass

def strip(a):
    while a and a[-1] == 0: a.pop()
    return a
def poly(a): return strip([b % M for b in a])
def add(a,b):
    return poly([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])
def sc(a,t): return poly([x*t for x in a])
def sub(a,b): return add(a,sc(b,-1))
def mul(a,b):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return poly(r)
def inv(a):
    if gcd(a,M)!=1: raise Nonunit()
    return pow(a,-1,M)
def qr(a,b):
    a=a[:]; q=[0]*max(0,len(a)-len(b)+1)
    il=inv(b[-1])
    while len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*il%M; q[k]=c
        for j,v in enumerate(b): a[j+k]=(a[j+k]-c*v)%M
        strip(a)
    return strip(q),a
def rem(a,b): return qr(a,b)[1]
def exact(a,b):
    q,r=qr(a,b); assert not r
    return q
def monic(a): return sc(a,inv(a[-1]))
def pinv(a,u):
    global M
    save=M
    try:
        M=p
        A,B=poly(u),rem(poly(a),poly(u)); x,y=[],[1]
        while B:
            k,r=qr(A,B); A,B=B,r; x,y=y,sub(x,mul(k,y))
        if len(A)!=1: raise Nonunit()
        z=rem(sc(x,inv(A[0])),poly(u))
    finally: M=save
    prec=p
    while prec<M:
        z=rem(mul(z,sub([2],mul(a,z))),u)
        prec*=prec
    assert rem(mul(a,z),u)==[1]
    return z
def ev(a,x):
    r=0
    for v in reversed(a): r=(r*x+v)%M
    return r
def Fmodel(e):
    f=[1]
    for z in e: f=mul(f,poly([-z,1]))
    return f
def reduceD(u,v):
    while len(u)-1>g:
        u=monic(exact(sub(f,mul(v,v)),u))
        v=rem(sc(v,-1),u)
    assert not rem(sub(f,mul(v,v)),u)
    return (u,v)
def pluspoint(D,x,y):
    u,v=D; h=poly([-x,1]); ux=ev(u,x); vx=ev(v,x)
    if ux % p:
        w=(y-vx)*inv(ux)%M
    elif ux==0 and (vx+y)%M==0:
        u=exact(u,h)
        return u,rem(v,u)
    elif ux==0 and (vx-y)%M==0:
        w=ev(exact(sub(f,mul(v,v)),u),x)*inv(2*y)%M
    else: raise Nonunit()
    return reduceD(mul(u,h),add(v,sc(u,w)))
def twice(D):
    u,v=D
    if u==[1]: return D
    w=rem(mul(exact(sub(f,mul(v,v)),u),pinv(sc(v,2),u)),u)
    return reduceD(mul(u,u),add(v,mul(u,w)))
def times(k,x,y):
    assert k>0
    D=(poly([-x,1]),poly([y]))
    for b in bin(k)[3:]:
        D=twice(D)
        if b=='1': D=pluspoint(D,x,y)
    return D
def pointorder(x,y):
    D=([1],[])
    for k in range(1,20001):
        D=pluspoint(D,x,y)
        if D==([1],[]): return k
    raise AssertionError("exceeded Weil bound")
def logdigit(e,x,y,n,power):
    global M,f
    M=p**power; f=Fmodel(e)
    for k in range(2,2000):
        try:
            a,v=times(k,x,y)
            b,w=times(k+n,x,y)
            if len(a)!=g+1 or len(b)!=g+1 or poly([v0%p for v0 in a])!=poly([v0%p for v0 in b]): continue
            assert poly([v0%p for v0 in v])==poly([v0%p for v0 in w])
            der=poly([i*a[i] for i in range(1,len(a))])
            pinv(der,a); pinv(sc(v,2),a)
        except Nonunit: continue
        if not all((i-j)%(p**(power-1))==0 for i,j in zip(a,b)): continue
        M=p
        u=poly(a)
        # Displace each simple root by -(b-a)/u'. Trace(H/u') is
        # the degree-(g-1) coefficient of H mod the monic degree-g u.
        du=poly([(i-j)//(p**(power-1)) for i,j in zip(a,b)])
        h=rem(mul(du,pinv(sc(poly(v),2),u)),u)
        ans=[]
        for _ in range(g):
            ans.append(h[g-1] if len(h)==g else 0)
            h=rem(mul(h,[0,1]),u)
        print("translate k",k,"u(kD)",a,"v(kD)",v,"u((k+n)D)",b,"v((k+n)D)",w)
        return tuple(ans)
    raise RuntimeError("no transverse translate")
for e,xs in [
    ((-10120,-1380,-1265,1012,1320),(0,3795,-4140)),
    ((-2223375,-1778700,-1617000,711480,847000,1270500,1617000),(0,))]:
    g=len(e)//2
    digits=[]
    for x in xs:
        y=isqrt(prod(x-z for z in e))
        assert y*y==prod(x-z for z in e) and y%17
        M=p; f=Fmodel(e)
        n=pointorder(x,y)
        for power in (2,3,4):
            h=logdigit(e,x,y,n,power)
            if any(h): break
        digits.append(h)
        print("g",g,"point",(x,y),"order mod 17",n,"log(nD)/17^",power-1,"mod 17",h,flush=True)
    if g==2:
        print("2x2 minors mod 17",[(a[0]*b[1]-a[1]*b[0])%17
               for i,a in enumerate(digits) for b in digits[i+1:]])
    else:
        h=digits[0]
        print("annihilator initial forms with nonzero constant",
              [tuple((h[j] if i==0 else -h[0] if i==j else 0)%17 for i in range(g))
               for j in range(1,g) if h[j]])
```
