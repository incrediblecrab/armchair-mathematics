```python
from functools import cache
from itertools import product
from math import comb, prod, factorial
from time import monotonic

# Seek one rank-five certificate covering all primes, extension degrees and dimensions.
# For e>=2 use p=2+s, q=p^2+t. The case e=1 (or d<=1) is pure PG.
@cache
def gb(v,n,k):
    if not 0 <= k <= n: return 0
    if not k: return 1
    return gb(v,n-1,k-1)+v**k*gb(v,n-1,k)

xs=(0,1,-1)
def D(g,x): return (-1)**g*sum(x**i for i in range(g+1))

@cache
def F(p,q,s,h,l,major):
    if s+l==0: return (1,1,1)
    out=[0,0,0]
    for j in range(s+1):
        for k in range(l+1):
            g=s+l-j-k
            if g==0: continue
            for b in range(min(j,h)+1):
                N=gb(p,h,b)*sum((1 if major else (-1)**i)*p**comb(i,2)*
                    gb(p,h-b,i)*gb(q,s-b-i,j-b-i) for i in range(min(h-b,j-b)+1))
                n=N*gb(p,l,k)*p**((h-b)*k)
                for u,v in enumerate(F(p,q,j,b,k,major)):
                    c=-D(g,xs[u])
                    out[u]+=n*v*(abs(c) if major else c)
    return tuple(out)

@cache
def local(p,q,j,b,k,major):
    g=5-j-k
    h=[v*(abs((-x)**g-D(g,x)) if major else (-x)**g-D(g,x))
       for v,x in zip(F(p,q,j,b,k,major),xs)]
    if major: return h[0],(h[1]+16*h[0]+h[2]+3)//4,h[2]
    c=h[1]-16*h[0]-h[2]
    assert c%4==0
    return h[0],c//4,h[2]

def factor_scale(p,q,a,j,k):
    return (gb(p,a+k,k)*prod(p**i-1 for i in range(a+k+1,5))*
            prod(q**i-1 for i in range(j-a+1,5)))

def parts(p,q,d,n,major):
    for k in range(min(4,n)+1):
        for j in range(min(d,4-k)+1):
            for a in range(j+1):
                S=[0,0,0]
                z=factor_scale(p,q,a,j,k)
                for b in range(a+1):
                    v=z*p**(comb(a-b,2)+(d-b)*k)*gb(p,a,b)
                    if not major: v*=(-1)**(a-b)
                    for i,c in enumerate(local(p,q,j,b,k,major)): S[i]+=v*c
                yield j,k,a,S

# A rigorous l1-norm bound, after all shifts, on each scaled gamma coefficient.
# At s=t=1 the bases are p=3, q=10. Gaussian polynomials are nonnegative.
# Replace each signed local summand by its l1 majorant and set U=V=W=2.
def bound(d,n):
    M=0
    for j,k,a,S in parts(3,10,d,n,True):
        v=(2**k*prod(2*3**(n-i)-1 for i in range(k))*
           prod(2*3**(d-i)-1 for i in range(a))*
           prod(4*10**(d-i)-1 for i in range(a,j)))
        M+=v*max(S)
    return M

regions=[(d,n,int(d==5),int(n==4)) for d,n in product(range(2,6),range(5)) if d+n>=5]
pure=(0,5,0,1)
M=max(bound(d,n) for d,n,_,_ in [pure]+regions)
K=(10*M*M).bit_length()+2
P=2+(1<<K)
print("balanced p-2 digit width:",K,"bits; maximum gamma l1 bound:",M,flush=True)

@cache
def facpoly(v,d,a,b):   # product_{a<=i<b} (v^(d-i) X-1)
    f=(1,)
    for i in range(a,b):
        c=v**(d-i)
        f=tuple(y*c-x for x,y in zip(f+(0,), (0,)+f))
    return f

@cache
def expansion(u,v,w):
    return [( (i,j,k),comb(u,i)*comb(v,j)*comb(w,k))
            for i,j,k in product(range(u+1),range(v+1),range(w+1))]

def gam(p,q,d,n,df,nf):
    raw={}
    for j,k,a,S in parts(p,q,d,n,False):
        fu=facpoly(p,d,0,a)
        fv=facpoly(q,d,a,j)
        fw=facpoly(p,n,0,k)
        for i,ai in enumerate(fu):
            for h,bh in enumerate(fv):
                for l,cl in enumerate(fw):
                    v=ai*bh*cl
                    key=(df*(i+h+k),df*h,nf*l)
                    t=raw.setdefault(key,[0,0,0])
                    for u in range(3): t[u]+=S[u]*v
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
            f[0]+=2*(b*b1)
            f[1]+=a*c1+a1*c
    return out

# Each scaled gamma term has q-degree <=
# 10 - binom(j-a+1,2) + sum_{i=a}^{j-1}(d-i) + binom(j,2).
# The last term bounds the q-degree of local F by summing j'*(s'-j')
# on its strict chains; signed rational-intersection corrections cannot increase it.
def qdeg(d,n):
    return max(10-comb(j-a+1,2)+sum(d-i for i in range(a,j))+comb(j,2)
               for k in range(min(n,4)+1) for j in range(min(d,4-k)+1) for a in range(j+1))

def translate(samples):
    # Recover monomial coefficients in t=q-p^2 using exact Newton interpolation in q.
    ds=samples[:]
    cs=[]
    for i in range(len(ds)):
        z,r=divmod(ds[0],factorial(i))
        assert not r
        cs.append(z)
        ds=[b-a for a,b in zip(ds,ds[1:])]
    h=[cs[-1]]
    for i in range(len(cs)-2,-1,-1):
        # Multiply by (p^2-i+t), exploiting p=2+2^K.
        h=[((x<<(2*K))+(x<<(K+2))+(4-i)*x+y)
           for x,y in zip(h+[0],[cs[i]]+h)]
    return h

# A negative signed digit forces a high bit in its ordinary base-2^K digit
# (or a negative packed integer). The l1 bound above excludes ambiguous carries.
@cache
def highmask(n):
    return ((1<<(K*n))-1)//((1<<K)-1) << (K-1)
def nonnegative(v):
    return v>=0 and not (v & highmask((v.bit_length()+K-1)//K))

start=monotonic()
for d,n,df,nf in [pure]+regions:
    purecase=(d,n,df,nf)==pure
    deg=0 if purecase else 2*qdeg(d,n)
    Q=[squares(gam(P,q,d,n,df,nf)) for q in ([2] if purecase else range(deg+1))]
    bad=[0,0,0]
    slots=0
    for key in Q[0]:
        rows=[f[key] for f in Q]
        h1,h2=([r[0] for r in rows],[r[1] for r in rows])
        if not purecase: h1,h2=translate(h1),translate(h2)
        for x,y in zip(h1,h2):
            slots+=1
            for i,c in enumerate((4,8,9)):
                bad[i]+=not nonnegative(x-c*y)
    # Strict discriminant at s=t=u=v=w=0.
    A,B,C=gam(2,2 if purecase else 4,d,n,df,nf)[0,0,0]
    assert B*B>4*A*C
    print(("pure PG m>=5" if purecase else (d,n,df,nf)),
          "deg bound",deg,"dimension/t slots",slots,
          "slots having negative p-2 coefficients for B^2-(4,8,9)AC:",bad,
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        print("stopping after completed region",flush=True)
        break
```
