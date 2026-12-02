```python
from collections import Counter
from math import isqrt
from time import monotonic
import numpy as np
import sympy as s

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

start = monotonic()
limit = 4000
x = s.symbols("x")
C = s.Poly(s.cyclotomic_poly(60, x), x, domain=s.ZZ)
pairs = sorted((p*q,p,q) for p in s.primerange(5,isqrt(limit)+1)
               for q in s.primerange(p+1,limit//p+1))
hit = {(7,11),(7,109),(11,17),(11,103),(11,113),(17,109),
       (103,109),(109,113)}

def stripped(n,p,q):
    # The exhaustive cyclotomic strip in run 2 covers this entire range.
    E = s.Poly.from_list(s.cyclotomic_poly(n,x,polys=True).all_coeffs()[::2],
                         x,domain=s.ZZ)
    m = int(tuple(sorted((p%120,q%120))) in hit)
    if m:
        H = E.exquo(C)
        assert not H.rem(C).is_zero
    else:
        H = E
    return list(map(int,H.all_coeffs()[::-1])),m

def trace(h):
    d = len(h)//2
    assert len(h)==2*d+1 and h==h[::-1]
    T = [h[d]]+[0]*d
    u,v = [2],[0,1]
    for j in range(1,d+1):
        a=h[d+j]
        if a:
            for i in range(j%2,j+1,2):
                T[i] += a*v[i]
        w=[0]+v
        for i in range((j-1)%2,len(u),2):
            w[i]-=u[i]
        u,v=v,w
    return T

def rem2(f,g):
    while f.bit_length()>=g.bit_length():
        f ^= g<<(f.bit_length()-g.bit_length())
    return f

def gcd2(f,g):
    while g:
        f,g=g,rem2(f,g)
    return f

sqbyte=[sum(1<<(2*j) for j in range(8) if b>>j&1).to_bytes(2,"big")
        for b in range(256)]

def degrees2(T):
    n=len(T)-1
    f=sum((c&1)<<i for i,c in enumerate(T))
    df=sum((T[i]&1)<<(i-1) for i in range(1,n+1,2))
    if gcd2(f,df)!=1:
        return None
    h,part,remaining=2,[],n
    for k in range(1,n+1):
        if remaining<2*k:
            if remaining:
                part.append(remaining)
            break
        bs=h.to_bytes((h.bit_length()+7)//8,"big")
        h=rem2(int.from_bytes(b"".join(sqbyte[b] for b in bs),"big"),f)
        new=gcd2(f,h^2).bit_length()-1-sum(j for j in part if k%j==0)
        assert 0<=new<=remaining and new%k==0
        part += [k]*(new//k)
        remaining-=new
    assert sum(part)==n
    return part

def degrees(T,p):
    if p==2:
        return degrees2(T)
    f=np.array([a%p for a in T],dtype=np.int64)
    def trim(a):
        nz=np.flatnonzero(a)
        return a[:nz[-1]+1] if len(nz) else a[:0]
    def divide(a,b,quot=False):
        a=a.copy()
        q=np.zeros(max(0,len(a)-len(b)+1),dtype=np.int64)
        inv=pow(int(b[-1]),-1,p)
        for k in range(len(q)-1,-1,-1):
            c=a[k+len(b)-1]*inv%p
            if c:
                q[k]=c
                a[k:k+len(b)]=(a[k:k+len(b)]-c*b)%p
        r=trim(a[:len(b)-1])
        if quot:
            assert not len(r)
            return q
        return r
    def gcd(a,b):
        a,b=trim(a),trim(b)
        while len(b):
            a,b=b,divide(a,b)
        return a*pow(int(a[-1]),-1,p)%p
    n=len(f)-1
    if len(gcd(f,np.arange(1,n+1)*f[1:]%p))!=1:
        return None
    if n==1:
        return [1]
    h=np.zeros(n,dtype=np.int64)
    h[1]=1
    k,part=1,[]
    while n>=2*k:
        rev=f[::-1]
        inv=np.zeros(n,dtype=np.int64)
        inv[0]=1
        for i in range(1,n):
            inv[i]=-np.dot(rev[1:i+1],inv[:i][::-1])%p
        def mul(a,b):
            c=np.convolve(a,b)%p
            L=len(c)-n
            q=(np.convolve(c[::-1][:L],inv[:L])[:L]%p)[::-1]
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
            f=divide(f,g,True)
            n=len(f)-1
            for j,diff in block:
                sub=gcd(g,diff)
                count,r=divmod(len(sub)-1,j)
                assert r==0
                part.extend([j]*count)
                g=divide(g,sub,True)
                if len(g)==1:
                    break
            assert len(g)==1
            if n>=2*k:
                r=divide(h,f)
                h=np.zeros(n,dtype=np.int64)
                h[:len(r)]=r
            break
    if n:
        part.append(n)
    assert sum(part)==len(T)-1
    return part

def real_witness(T):
    # Opposite nonzero signs give a root strictly between -2 and 2.
    for den in (1,2,4,8,16):
        lo=hi=None
        for a in range(-2*den,2*den+1):
            if den>1 and a%2==0:
                continue
            v,b=0,1
            for c in reversed(T):
                v,b=v*a+c*b,b*den
            if v<0:
                lo=(a,den)
            if v>0:
                hi=(a,den)
            if lo is not None and hi is not None:
                return lo,hi
    return None

print("backend", "FLINT integer factorization" if fmpz_poly else
      "trace modular degree intersections + interior real embedding",flush=True)
counts=Counter()
unresolved=[]
last=0
for n,p,q in pairs:
    if monotonic()-start>258:
        break
    h,m=stripped(n,p,q)
    if fmpz_poly is not None:
        H=fmpz_poly(h)
        unit,fac=H.factor()
        assert int(unit)==1
        if len(fac)!=1 or fac[0][1]!=1:
            check=fmpz_poly([1])
            for f,e in fac:
                check*=f**e
            assert check==H
            print("COUNTEREXAMPLE base split",n,2*n,"removed Phi60 power",m,
                  "factors (ascending coefficients, multiplicity)",
                  [([int(c) for c in f.coeffs()],e) for f,e in fac],flush=True)
            break
        counts[m]+=1
    else:
        T=trace(h)
        d=len(T)-1
        mask=(1<<(d+1))-1
        for ell in s.primerange(2,72):
            partition=degrees(T,ell)
            if partition is None:
                continue
            allowed=1
            for j in partition:
                allowed |= allowed<<j
            mask &= allowed
            if mask.bit_count()==2:
                break
        if mask.bit_count()!=2:
            unresolved.append((n,"trace",[i for i in range(1,d//2+1) if mask>>i&1]))
        elif real_witness(T) is None:
            unresolved.append((n,"discriminant"))
        else:
            counts[m]+=1
    last=n
    if (sum(counts.values())+len(unresolved))%40==0:
        print("through",last,"proved by Phi60 multiplicity",dict(counts),
              "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
print("final through",last,"proved by Phi60 multiplicity",dict(counts),
      "unresolved",unresolved,flush=True)
```
