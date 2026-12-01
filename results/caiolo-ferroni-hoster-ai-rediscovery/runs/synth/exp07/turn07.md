```python
from functools import cache
from collections import defaultdict
from math import comb, factorial
from time import monotonic

clock = monotonic()
Nmax = 75
C = cache(comb)

@cache
def S(n,k):
    if k < 0 or n < k: return 0
    return 1 if n == 0 else k*S(n-1,k)+S(n-1,k-1)

def reverse_mu(n,q):
    # At extension-field size Q the characteristic polynomial is (Q-1)/Q
    # times a leaf-coloring sum. With k occupied F_q cosets, the k colors
    # are distinct unless a,b alone split one coset into two colors.
    return (-1)**(n+2)*sum((-1)**k*factorial(k-1)*q**(k-1)*
        (k*k*S(n,k)+(q-1)*(k+1)**2*S(n-2,k-1)) for k in range(1,n+1))

assert [reverse_mu(7,q) for q in (2,73,79)] == [
    373231,4293280396367623,6915074260201273]
print("reverse nonzero-field independent exact H(0), N=73",
      [(q,reverse_mu(73,q)) for q in (2,73,79)],flush=True)

def add(D,p,d,v):
    for i,a in enumerate(p):
        z=v*a
        D[i]+=z
        D[i+d+1]-=z

def finish(D,r,H=False):
    a=[]
    s=0
    for v in D[:r+1]:
        s+=v
        a.append(s)
    if H: assert a.pop()==-(-1)**r
    assert a==a[::-1]
    return tuple(a)

def gamma(p):
    n=len(p)-1
    a=list(p)
    g=[]
    for j in range(n//2+1):
        g.append(a[j])
        for i in range(n-2*j+1):
            a[i+j]-=g[-1]*C(n-2*j,i)
    assert not any(a)
    return g

def ipoly(p,a,s):
    z=p[-1]
    for i,b in enumerate(p[-2::-1],1):
        z=z*a+(b<<(s*i))
    return z

def uniform(R):
    R=[p for p in R if any(p)]
    deg=len(R[0])-1
    assert all(len(p)==deg+1 for p in R)
    if not all(p[0]>0 and p[-1]>0 for p in R):
        return []
    for div in (8,32):
        sig=1
        W=[]
        for e in range(-Nmax-35,17):
            sh=div.bit_length()-1+max(-e,0)
            for i in range(div,2*div):
                a=-i<<max(e,0)
                if (sig*ipoly(R[0],a,sh)<0 and sig*ipoly(R[-1],a,sh)<0
                    and all(sig*ipoly(p,a,sh)<0 for p in R[1:-1])):
                    sig=-sig
                    W.append((e,i,div))
        if sig!=(-1)**deg: W.append("-infinity")
        if len(W)==deg: break
    return W

@cache
def B(n,k,t):
    if k<0 or n<k: return 0
    return 1 if n==0 else (t+k)*B(n-1,k,t)+B(n-1,k-1,t)

def row(h,l,uv,ab,w):
    for j in range(1,h+1):
        for k in range(l+1):
            a=B(l,k,0)-ab*B(l-2,k-1,0)
            b=ab*B(l-2,k-2,0)
            c=B(l,k,j*w)-ab*B(l-2,k-1,j*w)
            e=ab*B(l-2,k-2,j*w)
            for hit,pair in [(0,(a-b,b)),(1,(c-a-e+b,e-b))]:
                if not hit and j<h and uv: continue
                for hole,v in enumerate(pair):
                    if v: yield j,k,int(j==2 and uv and not hit),hole,v*w**(h-j)

@cache
def trow(h,l,u,a):
    return tuple(row(h,l,u,a,1))

@cache
def tip(h,l,u,a):
    return fieldrec(h,l,u,a,1,None)

def fieldrec(h,l,u,a,ntip,rec):
    r=h+l-ntip
    if not r: return (1,)
    D=[0]*(r+2)
    for t in range(ntip,2):
        rr=trow(h,l,u,a) if t else row(h,l,u,a,q)
        for j,k,b,c,v in rr:
            d=r-(j+k-t)
            if d:
                p=tip(j,k,b,c) if t else rec(j,k,b,c)
                add(D,p,d,v if d%2 else -v)
    return finish(D,r,True)

samples=defaultdict(list)
for q in range(2,Nmax+4):
    @cache
    def untip(h,l,u,a):
        return fieldrec(h,l,u,a,0,untip)
    for n in range(Nmax,max(1,q-4),-1):
        samples[n].append(gamma(untip(2,n,1,1)))
    untip.cache_clear()
    B.cache_clear()
    if q%30==0: print("field interpolation samples through",q,round(monotonic()-clock,1),flush=True)

def newton(y,D):
    # Nodes 2,3,...; recover coefficients in q-2. Along an untipped
    # flag the total exponent of q is bounded by the total block loss.
    m=len(y[0])
    R=[[0]*m for _ in range(D+1)]
    z=[1]
    for k in range(D+1):
        for j,a in enumerate(z):
            v=a*(factorial(D)//factorial(k))
            for i,b in enumerate(y[0]): R[j][i]+=v*b
        y=[[b-a for a,b in zip(p,r)] for p,r in zip(y,y[1:])]
        z=[u-k*v for u,v in zip([0]+z,z+[0])]
    f=factorial(D)
    assert all(a%f==0 for p in R for a in p)
    return [[a//f for a in p] for p in R]

wins=[]
for n in range(2,Nmax+1):
    assert len(samples[n])>=n+2
    T=newton(samples[n][:n+2],n+1)
    w=uniform(T)
    if len(w)==(n+1)//2: wins.append(n)
    else: print("field inconclusive",n,len(w),flush=True)
    if n==73: print("field uniform sign witnesses N=73: (e,i,b) means -i*2^e/b",w,flush=True)
print("field q>=2 certified N, inclusive range and exceptions",2,Nmax,
      sorted(set(range(2,Nmax+1))-set(wins)),round(monotonic()-clock,1),flush=True)

@cache
def U(n,e):
    if e==0: return 1
    if e<0 or e>=n: return 0
    return sum(C(n-1,k-1)*(1 if k==1 else k**(k-2))*U(n-k,e-k+1)
               for k in range(1,e+2))

@cache
def full(n):
    A=defaultdict(int)
    for t in range(n+1):
        for k in range(n-t+1):
            c=C(n,t)*C(n-t,k)
            f=t*(t+k)**(k-1) if k else 1
            g=t*(t-1)*2**(t-2)*(t+k)**k if t>=2 else 0
            for b in range(max(1,n-t-k)):
                v=c*U(n-t-k,b)
                if f:
                    A[0,t,k+b]+=v*(f<<t)
                    if t: A[1,t,k+b]+=v*f
                if g: A[0,t,k+b+1]+=v*g
    return dict(A)

@cache
def parts(n,s):
    A=defaultdict(int)
    for k in range(1,n+1):
        for a in range(s+1):
            for b in range(s-a+1):
                v=C(s,a)*C(s-a,b)*(-1)**a*S(n-2*a-2*b,k-a-2*b)
                for i in range(b+1): A[k,i]+=v*C(b,i)*(-1)**(b-i)
    return [(k,i,v) for (k,i),v in A.items() if v]

@cache
def graphic(n,s):
    if n==1: return (1,)
    D=[0]*(n+1)
    for k,i,v in parts(n,s):
        d=n-k
        if d: add(D,graphic(k,i),d,-v*(-1)**d)
    return finish(D,n-1,True)

@cache
def bridge(n,s):
    D=[0]*(n+2)
    for k,i,v in parts(n,s):
        d=n-k+1
        add(D,graphic(k,i),d,-v*(-1)**d)
    return finish(D,n,True)

@cache
def boolean(r):
    if not r: return (1,)
    D=[0]*(r+2)
    for k in range(r):
        d=r-k
        add(D,boolean(k),d,-C(r,k)*(-1)**d)
    return finish(D,r)

@cache
def K(t,j):
    if t==1: return boolean(2+j)
    r=t+j+1
    D=[0]*(r+2)
    sep=[0]*r
    for h in range(t+1):
        for b in range(j+1):
            v=C(t,h)*C(j,b)
            sep[h+b]+=v<<h
            if h and (h,b)!=(t,j):
                d=t+j-h-b
                add(D,K(h,b),d,-v*(-1)**d)
    for k,v in enumerate(sep):
        d=r-k
        add(D,boolean(k),d,-v*(-1)**d)
    return finish(D,r)

def conv(p,q):
    n=len(p)+len(q)-2
    z=[0]*(n//2+1)
    for i in range(min(len(z),len(p))):
        for j in range(min(len(z)-i,len(q))):
            z[i+j]+=p[i]*q[j]
    return z

def generic(n):
    r=n+2
    F=full(n)
    E=full(n-2)
    D=C(n,2)
    Z=[[0]*((n+1)//2+1) for _ in range(n)]
    @cache
    def simple(h,d,s):
        return conv(boolean(h),bridge(d,s))
    for (joined,t,j),v in F.items():
        w,rem=divmod(v*(D-j),D)
        assert not rem
        e=E.get((joined,t,j),0)
        h=t+j+joined
        uv=int(t==0)
        for s,b in ((uv,w-e),(uv+1,e)):
            if not b: continue
            p=conv(K(t,j),bridge(r-h,s)) if joined else simple(h,r-h,s)
            for i,c in enumerate(p): Z[j][i]+=b*c
    G=[gamma(a+a[:r-len(a)][::-1]) for a in Z]
    R=[[0]*len(G[0]) for _ in G]
    for j,p in enumerate(G):
        for k in range(j+1):
            v=C(j,k)
            for i,c in enumerate(p): R[k][i]+=v*c
    return R

wins=[]
for n in [73,74,75]+list(range(2,73)):
    R=generic(n)
    if n==73:
        assert R[0][0]==70499420953121237002087379221284348911831100423974386192442083635724141504086559417084790201707106513195808608285450799947797622333072922
    w=uniform(R)
    if len(w)==(n+1)//2: wins.append(n)
    else: print("generic inconclusive",n,len(w),flush=True)
    if n==73: print("generic uniform sign witnesses N=73",w,flush=True)
    if n%10==0 or n>=73:
        print("generic finished N",n,"uniform brackets",len(w),
              "elapsed",round(monotonic()-clock,1),flush=True)
print("generic m>=1 certified N, inclusive range and exceptions",2,Nmax,
      sorted(set(range(2,Nmax+1))-set(wins)),round(monotonic()-clock,1),flush=True)
```
