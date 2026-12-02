```python
from functools import cache
from itertools import product
from math import comb, prod, factorial
from time import monotonic

# Same family, R=6: gamma is still quadratic. Test all fields/dimensions
# simultaneously, including the sharper candidate 3B^2 >= 16AC.
R=6
K0=R-1

@cache
def gb(v,n,k):
    if not 0<=k<=n: return 0
    if not k: return 1
    return gb(v,n-1,k-1)+v**k*gb(v,n-1,k)

@cache
def J(g):
    return tuple((-1)**i*comb(g-i,i) for i in range(g//2+1))

@cache
def F(p,q,s,h,l,major):
    r=s+l
    if not r: return (1,)
    out=[0]*(r//2+1)
    for j in range(s+1):
        for b in range(min(h,j)+1):
            N=gb(p,h,b)*sum((1 if major else (-1)**i)*p**comb(i,2)*
                gb(p,h-b,i)*gb(q,s-b-i,j-b-i) for i in range(min(j-b,h-b)+1))
            for k in range(min(l,r-j-1)+1):
                g=r-j-k
                mult=N*gb(p,l,k)*p**((h-b)*k)
                for i,x in enumerate(F(p,q,j,b,k,major)):
                    for t,y in enumerate(J(g)):
                        out[i+t]+=mult*x*(abs(y) if major else (-1)**(g+1)*y)
    return tuple(out)

@cache
def local(p,q,j,b,k,major):
    g=R-j-k
    h=[0,0,0]
    for i,x in enumerate(F(p,q,j,b,k,major)):
        for t,y in enumerate(J(g-1)):
            h[i+t]+=x*(abs(y) if major else (-1)**(g+1)*y)
    return tuple(h)

def parts(p,q,d,n,major):
    for k in range(min(K0,n)+1):
        for j in range(min(d,K0-k)+1):
            for a in range(j+1):
                S=[0,0,0]
                z=(gb(p,a+k,k)*prod(p**i-1 for i in range(a+k+1,R))*
                   prod(q**i-1 for i in range(j-a+1,R)))
                for b in range(a+1):
                    v=z*p**(comb(a-b,2)+(d-b)*k)*gb(p,a,b)
                    if not major: v*=(-1)**(a-b)
                    for i,c in enumerate(local(p,q,j,b,k,major)): S[i]+=v*c
                yield j,k,a,S

def bound(d,n):
    M=0
    for j,k,a,S in parts(3,10,d,n,True):
        v=(2**k*prod(2*3**(n-i)-1 for i in range(k))*
           prod(2*3**(d-i)-1 for i in range(a))*
           prod(4*10**(d-i)-1 for i in range(a,j)))
        M+=v*max(S)
    return M

regions=[(d,n,int(d==R),int(n==K0)) for d,n in product(range(2,R+1),range(K0+1)) if d+n>=R]
pure=(0,R,0,1)
M=max(bound(d,n) for d,n,_,_ in [pure]+regions)
width=(20*M*M).bit_length()+2
P=2+(1<<width)
print("R=6; coefficient l1 bound per gamma polynomial",M,
      "; balanced digit width",width,flush=True)

@cache
def factors(v,d,a,b):
    f=(1,)
    for i in range(a,b):
        f=tuple(y*v**(d-i)-x for x,y in zip(f+(0,), (0,)+f))
    return f

@cache
def expansion(u,v,w):
    return [((i,j,k),comb(u,i)*comb(v,j)*comb(w,k))
            for i,j,k in product(range(u+1),range(v+1),range(w+1))]

def gam(p,q,d,n,df,nf):
    raw={}
    for j,k,a,S in parts(p,q,d,n,False):
        for i,x in enumerate(factors(p,d,0,a)):
            for h,y in enumerate(factors(q,d,a,j)):
                for l,z in enumerate(factors(p,n,0,k)):
                    key=(df*(i+h+k),df*h,nf*l)
                    t=raw.setdefault(key,[0,0,0])
                    w=x*y*z
                    for u in range(3): t[u]+=S[u]*w
    G={}
    for key,S in raw.items():
        for k,c in expansion(*key):
            t=G.setdefault(k,[0,0,0])
            for i in range(3): t[i]+=c*S[i]
    return G

def squares(G):
    out={}
    items=list(G.items())
    for i,((u,v,w),(a,b,c)) in enumerate(items):
        key=2*u,2*v,2*w
        f=out.setdefault(key,[0,0])
        f[0]+=b*b
        f[1]+=a*c
        for (u1,v1,w1),(a1,b1,c1) in items[:i]:
            key=u+u1,v+v1,w+w1
            f=out.setdefault(key,[0,0])
            f[0]+=2*b*b1
            f[1]+=a*c1+a1*c
    return out

def qdeg(d,n):
    return max(15-comb(j-a+1,2)+sum(d-i for i in range(a,j))+comb(j,2)
               for k in range(min(n,K0)+1) for j in range(min(d,K0-k)+1) for a in range(j+1))

def translate(samples):
    ds=samples[:]
    cs=[]
    for i in range(len(ds)):
        z,r=divmod(ds[0],factorial(i))
        assert not r
        cs.append(z)
        ds=[b-a for a,b in zip(ds,ds[1:])]
    h=[cs[-1]]
    for i in range(len(cs)-2,-1,-1):
        h=[((x<<(2*width))+(x<<(width+2))+(4-i)*x+y)
           for x,y in zip(h+[0],[cs[i]]+h)]
    return h

@cache
def highmask(n):
    return ((1<<(width*n))-1)//((1<<width)-1) << (width-1)
def nonnegative(v):
    return v>=0 and not (v & highmask((v.bit_length()+width-1)//width))

start=monotonic()
for d,n,df,nf in [pure]+regions:
    purecase=(d,n,df,nf)==pure
    deg=0 if purecase else 2*qdeg(d,n)
    Q=[squares(gam(P,q,d,n,df,nf)) for q in ([2] if purecase else range(deg+1))]
    bad=[0,0]
    slots=0
    for key in Q[0]:
        rows=[f[key] for f in Q]
        h1,h2=([r[0] for r in rows],[r[1] for r in rows])
        if not purecase: h1,h2=translate(h1),translate(h2)
        for x,y in zip(h1,h2):
            slots+=1
            bad[0]+=not nonnegative(x-4*y)
            bad[1]+=not nonnegative(3*x-16*y)
    A,B,C=gam(2,2 if purecase else 4,d,n,df,nf)[0,0,0]
    assert B*B>4*A*C
    print(("pure PG m>=6" if purecase else (d,n,df,nf)),
          "degree bound",deg,"dimension/t slots",slots,
          "negative slots for Delta,3B^2-16AC",bad,
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
```
