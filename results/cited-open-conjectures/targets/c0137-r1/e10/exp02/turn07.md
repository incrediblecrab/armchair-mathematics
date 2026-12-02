```python
from collections import Counter
from math import isqrt
from time import monotonic
import numpy as np
import sympy as s

start = monotonic()
x = s.symbols("x")
C = s.Poly(s.cyclotomic_poly(60, x), x, domain=s.ZZ)
pairs = sorted((p*q,p,q) for p in s.primerange(5,isqrt(4000)+1)
               for q in s.primerange(p+1,4000//p+1) if p*q > 2987)

def make_trace(n):
    E = s.Poly.from_list(s.cyclotomic_poly(n,x,polys=True).all_coeffs()[::2],
                         x,domain=s.ZZ)
    Q,R = E.div(C)
    m = int(R.is_zero)
    H = Q if m else E
    h = list(map(int,H.all_coeffs()[::-1]))
    d = len(h)//2
    assert h == h[::-1] and len(h) == 2*d+1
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
    return T,m

def rem2(f,g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f

def gcd2(f,g):
    while g:
        f,g = g,rem2(f,g)
    return f

sq = [sum(1<<(2*j) for j in range(8) if b>>j&1).to_bytes(2,"big")
      for b in range(256)]

def partition2(T):
    n=len(T)-1
    f=sum((c&1)<<i for i,c in enumerate(T))
    df=sum((T[i]&1)<<(i-1) for i in range(1,n+1,2))
    if gcd2(f,df)!=1:
        return None
    h,part,remaining=2,[],n
    for j in range(1,n+1):
        if remaining<2*j:
            if remaining:
                part.append(remaining)
            break
        bs=h.to_bytes((h.bit_length()+7)//8,"big")
        h=rem2(int.from_bytes(b"".join(sq[b] for b in bs),"big"),f)
        v=gcd2(f,h^2).bit_length()-1-sum(k for k in part if j%k==0)
        assert 0<=v<=remaining and v%j==0
        part += [j]*(v//j)
        remaining-=v
    assert sum(part)==n
    return part

def partition(T,p):
    if p==2:
        return partition2(T)
    f=np.array([a%p for a in T],dtype=np.int64)
    one=np.ones(1,dtype=np.int64)
    iv=[0]+[pow(i,-1,p) for i in range(1,p)]
    def trim(a):
        while len(a) and not a[-1]:
            a=a[:-1]
        return a
    def divide(a,b,quot=False):
        a=a.copy()
        m=len(b)-1
        L=len(a)-m
        q=np.zeros(max(0,L),dtype=np.int64) if quot else None
        lc=iv[b[-1]]
        for k in range(L-1,-1,-1):
            c=a[k+m]*lc%p
            if c:
                a[k:k+m]-=c*b[:m]
                if quot:
                    q[k]=c
        r=trim(a[:m]%p)
        if quot:
            assert len(r)==0
            return q
        return r
    def gcd(a,b):
        a,b=trim(a),trim(b)
        while len(b)>1:
            if len(a)==len(b)+1:
                m=len(b)-1
                inv=iv[b[-1]]
                u=a[-1]*inv%p
                v=(a[-2]-u*b[-2])*inv%p
                r=a[:m]-v*b[:m]
                r[1:]-=u*b[:m-1]
                a,b=b,trim(r%p)
            else:
                a,b=b,divide(a,b)
        return one if len(b) else a*iv[a[-1]]%p
    n=len(f)-1
    if len(gcd(f,np.arange(1,n+1)*f[1:]%p))!=1:
        return None
    if n==1:
        return [1]
    j,part=1,[]
    h=np.zeros(n,dtype=np.int64)
    h[1]=1
    while n>=2*j:
        inv=np.zeros(n,dtype=np.int64)
        inv[0]=1
        rev=f[::-1]
        for k in range(1,n):
            inv[k]=-np.dot(rev[1:k+1],inv[:k][::-1])%p
        fd=f.astype(np.float64)
        idense=inv.astype(np.float64)
        # Direct convolution of nonnegative integer residues: every product
        # and partial sum is an exactly representable binary64 integer.
        assert (n+1)*(p-1)**2 < 2**53
        def mul(a,b):
            c=np.convolve(a.astype(np.float64),b.astype(np.float64)).astype(np.int64)%p
            L=len(c)-n
            q=(np.convolve(c[::-1][:L].astype(np.float64),idense[:L])[:L]
               .astype(np.int64)%p)[::-1]
            return (c[:n]-np.convolve(q.astype(np.float64),fd)[:n].astype(np.int64))%p
        while n>=2*j:
            block=[]
            acc=None
            for k in range(j,min(j+14,n//2+1)):
                base=h
                for bit in bin(p)[3:]:
                    h=mul(h,h)
                    if bit=="1":
                        h=mul(h,base)
                diff=h.copy()
                diff[1]=(diff[1]-1)%p
                block.append((k,diff))
                acc=diff if acc is None else mul(acc,diff)
            j+=len(block)
            g=gcd(f,acc)
            if len(g)==1:
                continue
            f=divide(f,g,True)
            n=len(f)-1
            for k,diff in block:
                sub=gcd(g,diff)
                count,r=divmod(len(sub)-1,k)
                assert r==0
                part.extend([k]*count)
                g=divide(g,sub,True)
                if len(g)==1:
                    break
            assert len(g)==1
            if n>=2*j:
                r=divide(h,f)
                h=np.zeros(n,dtype=np.int64)
                h[:len(r)]=r
            break
    if n:
        part.append(n)
    assert sum(part)==len(T)-1
    return part

def sign_witness(T):
    signs={}
    for den in (1,2,4,8,16,32):
        for a in range(-2*den,2*den+1):
            if den>1 and not a%2:
                continue
            v,b=0,1
            for c in reversed(T):
                v,b=v*a+c*b,b*den
            if v:
                signs[v>0]=(a,den)
            if len(signs)==2:
                return signs[False],signs[True]
    return None

for n,ell,expected in [(505,2,[100]),(697,5,[2,158]),
                       (1073,7,[2,9,10,14,217])]:
    assert partition(make_trace(n)[0],ell)==expected

counts=Counter()
unresolved=[]
last_cert=None
for i,(n,p,q) in enumerate(pairs):
    if monotonic()-start>267:
        break
    T,m=make_trace(n)
    d=len(T)-1
    mask=(1<<(d+1))-1
    used=[]
    for ell in s.primerange(2,90):
        part=partition(T,ell)
        if part is None:
            continue
        allowed=1
        for j in part:
            allowed|=allowed<<j
        if allowed&mask != mask:
            used.append((ell,part))
        mask &= allowed
        if mask.bit_count()==2:
            break
    signs=sign_witness(T)
    if mask.bit_count()==2 and signs:
        counts[m]+=1
        last_cert=(n,p,q,d,m,signs,used)
    else:
        unresolved.append((n,[j for j in range(1,d//2+1) if mask>>j&1],signs))
    if (i+1)%25==0:
        print("additional",i+1,"through",n,"proved",dict(counts),
              "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
print("remaining range size",len(pairs),"additional proved",dict(counts),
      "unresolved",unresolved,"last exact trace certificate",last_cert,flush=True)
```
