```python
from collections import Counter
from functools import cache
from math import isqrt, prod
from time import monotonic
import numpy as np
import sympy as s

x = s.symbols("x")
start = monotonic()
limit = 1600
pairs = sorted((p*q,p,q) for p in s.primerange(5,isqrt(limit)+1)
               for q in s.primerange(p+1,limit//p+1))
Dmax = max((p-1)*(q-1)//2 for _,p,q in pairs)
bound = Dmax*(1+(2*Dmax*Dmax).bit_length())
orders = {}
for k,v in enumerate(s.sieve.totientrange(1,bound+1),1):
    if v <= Dmax:
        orders.setdefault(int(v),[]).append(k)

@cache
def at2(k):
    return ((1<<k)-1)//prod(at2(int(j)) for j in s.divisors(k)[:-1])

def cyclo(k):
    return s.Poly(s.cyclotomic_poly(k,x,polys=True),x,domain=s.ZZ)

def trace(h):
    d = len(h)//2
    assert len(h)==2*d+1 and h==h[::-1]
    T = [h[d]]+[0]*d
    u,v = [2],[0,1]
    for j in range(1,d+1):
        for i,c in enumerate(v):
            T[i] += c*h[d+j]
        w = [0]+v
        for i,c in enumerate(u):
            w[i] -= c
        u,v = v,w
    return T

def rem2(f,g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f

def gcd2(f,g):
    while g:
        f,g = g,rem2(f,g)
    return f

table = [sum((1<<(2*j)) for j in range(8) if b>>j&1) for b in range(256)]
def degrees2(T):
    n = len(T)-1
    f = sum((c&1)<<i for i,c in enumerate(T))
    df = sum((T[i]&1)<<(i-1) for i in range(1,n+1,2))
    if gcd2(f,df)!=1:
        return None
    h,part,remaining = 2,[],n
    for k in range(1,n+1):
        if remaining < 2*k:
            if remaining:
                part.append(remaining)
            break
        bs = h.to_bytes((h.bit_length()+7)//8,"big")
        h = rem2(int.from_bytes(b"".join(table[b].to_bytes(2,"big") for b in bs),"big"),f)
        g = gcd2(f,h^2).bit_length()-1
        new = g-sum(j for j in part if k%j==0)
        assert 0<=new<=remaining and new%k==0
        part += [k]*(new//k)
        remaining -= new
    assert sum(part)==n
    return part

def degrees(T,p):
    if p==2:
        return degrees2(T)
    f = np.array([a%p for a in T],dtype=np.int64)
    def trim(a):
        nz = np.flatnonzero(a)
        return a[:nz[-1]+1] if len(nz) else a[:0]
    def divrem(a,b,quot=False):
        a = a.copy()
        q = np.zeros(max(0,len(a)-len(b)+1),dtype=np.int64)
        inv = pow(int(b[-1]),-1,p)
        for k in range(len(q)-1,-1,-1):
            c = a[k+len(b)-1]*inv%p
            if c:
                q[k]=c
                a[k:k+len(b)] = (a[k:k+len(b)]-c*b)%p
        r = trim(a[:len(b)-1])
        if quot:
            assert not len(r)
            return q
        return r
    def gcd(a,b):
        a,b = trim(a),trim(b)
        while len(b):
            a,b = b,divrem(a,b)
        return a*pow(int(a[-1]),-1,p)%p
    n = len(f)-1
    if len(gcd(f,np.arange(1,n+1)*f[1:]%p))!=1:
        return None
    if n==1:
        return [1]
    h = np.zeros(n,dtype=np.int64)
    h[1]=1
    k,part = 1,[]
    while n >= 2*k:
        rev = f[::-1]
        inv = np.zeros(n,dtype=np.int64)
        inv[0]=1
        for i in range(1,n):
            inv[i] = -np.dot(rev[1:i+1],inv[:i][::-1])%p
        def mul(a,b):
            c = np.convolve(a,b)%p
            L = len(c)-n
            q = (np.convolve(c[::-1][:L],inv[:L])[:L]%p)[::-1]
            return (c[:n]-np.convolve(q,f)[:n])%p
        while n>=2*k:
            block=[]
            acc=None
            for j in range(k,min(k+12,n//2+1)):
                base=h
                for bit in bin(p)[3:]:
                    h=mul(h,h)
                    if bit=="1":
                        h=mul(h,base)
                diff=h.copy()
                diff[1]=(diff[1]-1)%p
                block.append((j,diff))
                acc=diff if acc is None else mul(acc,diff)
            k+=len(block)
            g=gcd(f,acc)
            if len(g)==1:
                continue
            f=divrem(f,g,True)
            n=len(f)-1
            for j,diff in block:
                sub=gcd(g,diff)
                count,r=divmod(len(sub)-1,j)
                assert r==0
                part.extend([j]*count)
                g=divrem(g,sub,True)
                if len(g)==1:
                    break
            assert len(g)==1
            if n>=2*k:
                r=divrem(h,f)
                h=np.zeros(n,dtype=np.int64)
                h[:len(r)]=r
            break
    if n:
        part.append(n)
    assert sum(part)==len(T)-1
    return part

def simple_nonsquare(T):
    # A sign change gives a real embedding with t^2-4 negative.
    for den in (1,2,4,8):
        signs=[]
        for a in range(-2*den,2*den+1):
            v,b = 0,1
            for c in T[::-1]:
                v,b=v*a+c*b,b*den
            signs.append((v>0)-(v<0))
        if min(signs)<0<max(signs):
            return True
    for p in s.primerange(3,180):
        t=[c%p for c in T]
        for a in range(p):
            if pow((a*a-4)%p,(p-1)//2,p)!=p-1:
                continue
            v,dv=0,0
            for c in t[::-1]:
                v,dv=(v*a+c)%p,(dv*a+v)%p
            if v==0 and dv:
                return True
    return False

C=cyclo(60)
unresolved=[]
counts=Counter()
last=0
for n,p,q in pairs:
    if monotonic()-start>267:
        break
    E=s.Poly.from_list(cyclo(n).all_coeffs()[::2],x,domain=s.ZZ)
    H=E
    m=0
    while H.degree()>=C.degree():
        Q,R=H.div(C)
        if not R.is_zero:
            break
        H,m=Q,m+1
    T=trace(list(map(int,H.all_coeffs()[::-1])))
    d=len(T)-1
    mask=(1<<(d+1))-1
    for l in s.primerange(2,54):
        partition=degrees(T,l)
        if partition is None:
            continue
        allowed=1
        for j in partition:
            allowed|=allowed<<j
        mask &= allowed
        if mask.bit_count()==2:
            break
    reason=None
    if mask.bit_count()!=2:
        reason=("trace", [i for i in range(1,d//2+1) if mask>>i&1])
    elif not simple_nonsquare(T):
        reason=("lift",)
    else:
        z=int(H.eval(2))
        matching=[k for k in orders[2*d] if at2(k)==z and H==cyclo(k)]
        if matching:
            reason=("cyclotomic",matching)
    if reason:
        unresolved.append((n,p,q,reason))
        print("unresolved",unresolved[-1],flush=True)
    else:
        counts[(m,"proved")]+=1
    last=n
    if (sum(counts.values())+len(unresolved))%40==0:
        print("through",last,dict(counts),"unresolved",len(unresolved),
              "seconds",round(monotonic()-start,1),flush=True)
print("finished through",last,"of",pairs[-1][0],"counts by Phi60 multiplicity",
      dict(counts),"unresolved",unresolved,flush=True)
```
