```python
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
from time import monotonic

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

B = 640
DEN = factorial(19)
BOUND = (DEN*20*comb(29,10)*121*factorial(10)**2*
         comb(28,19)*factorial(19)*4**19)
assert 4 * BOUND * 10 * (1 << (33*9)) < 1 << B

@cache
def ga(n,k,s):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return mpz(1)
    return ga(n-1,k-1,s) + (ga(n-1,k,s) << (s*k))

def fold(rows,r,aug):
    n = r+int(aug)
    p = [0]*(n+1)
    for m in range(r):
        h = r-m
        for i,c in enumerate(rows[m]):
            v = c if h&1 else -c
            p[i] += v
            p[i+h+int(aug)] -= v
    for i in range(1,n): p[i] += p[i-1]
    return tuple(p[:n])

def accum(row,p,c):
    for i,v in enumerate(p): row[i] += c*v

@cache
def open_aug(f,j,s):
    if f+j == 0: return (1,)
    rows = [[0]*(m+1) for m in range(f+j)]
    for i in range(f+1):
        for v in range(j+1):
            if i+v < f+j:
                accum(rows[i+v],open_aug(i,v,s),ga(f,i,s)*comb(j,v))
    return fold(rows,f+j,True)

@cache
def eligible(k,j,L,s):
    if L > min(k,j): return 0
    if L == 0:
        n = ((mpz(1)<<(s*k))-1)//((mpz(1)<<s)-1)
        return comb(int(n),j)
    return eligible(k,j,L-1,s)-ga(k,L-1,s)*eligible(L-1,j,L-1,s)

def encoded(u,v):
    s,h = B*u,B*v
    for a in range(2,11):
        closed = []
        for b in range(11):
            n = a+b
            rows = [[0]*(i+1) for i in range(n)]
            for f in range(a):
                for j in range(n-f):
                    c = eligible(b,j,max(0,j-a+f+1),h)
                    if c: accum(rows[f+j],open_aug(f,j,s),ga(a,f,s)*c)
            for k,p in enumerate(closed): accum(rows[a+k],p,ga(b,k,h))
            closed.append(fold(rows,n,True))
            for r in range(a+2,n+1):
                H = fold(rows,r,False)
                R = r-1
                g = []
                for i in range(R//2+1):
                    g.append(H[i]-sum(c*comb(R-2*j,i-j) for j,c in enumerate(g)))
                yield (a,b,r),tuple(DEN*c for c in g)

def leading(x):
    e = int(x.bit_length())//B
    c = int((x+(mpz(1)<<(B*e-1)))>>(B*e)) if e else int(x)
    assert 0 < c <= BOUND
    return e,c

def edges(g):
    L = list(map(leading,g))
    hull=[]
    for j,(y,_) in enumerate(L):
        while len(hull)>=2:
            i,k=hull[-2:]
            if (L[k][0]-L[i][0])*(j-k) > (y-L[k][0])*(k-i): break
            hull.pop()
        hull.append(j)
    for i,k in zip(hull,hull[1:]):
        s,rem=divmod(L[i][0]-L[k][0],k-i)
        assert not rem and all(L[j][0]==L[i][0]-s*(j-i) for j in range(i,k+1))
        p=[v for _,v in L[i:k+1]]
        div=gcd(*p)
        yield i,k,s,tuple(v//div for v in p)

def rat(m,e):
    n,d=m<<max(0,e),1<<max(0,-e)
    h=gcd(n,d)
    return n//h,d//h

grid=[rat(m,e-3) for e in range(-29,21) for m in range(8,16)]

def ev(p,n,d):
    v=p[-1]
    w=1
    for c in p[-2::-1]:
        w*=d
        v=v*n+w*c
    return v

@cache
def brackets(p):
    old=1
    crossings=[]
    prev=-1
    for idx,(n,d) in enumerate(grid):
        x=ev(p,-n,d)
        if x==0: continue
        sign=1 if x>0 else -1
        if sign!=old:
            crossings.append((prev,idx))
            old=sign
        prev=idx
    assert len(crossings)==len(p)-1 and crossings[0][0]>=0
    return crossings

def separators(g):
    d=len(g)-1
    out=[]
    for i,k,s,p in edges(g):
        br=brackets(p)
        for h,(_,hi) in enumerate(br):
            j=i+h+1
            if j==d: break
            idx=(hi+br[h+1][0])//2 if h+1<len(br) else hi+8
            n,den=grid[idx]
            out.append((s,n,den))
    return out

BASE=1<<B
HALF=BASE>>1

def decode(x):
    assert x>0
    x=int(x)
    step=B//8
    raw=x.to_bytes(((x.bit_length()+B-1)//B)*step,'little')
    p=[]
    carry=0
    for i in range(0,len(raw),step):
        v=int.from_bytes(raw[i:i+step],'little')+carry
        carry=int(v>=HALF)
        p.append(v-BASE*carry)
    if carry: p.append(carry)
    assert p[-1]>0
    return p

def cert(p,T):
    # All intermediate Horner values nonnegative at T imply P(t)>0 for t>=T.
    v=0
    for c in reversed(p):
        v=T*v+c
        if v<0: return False
    return v>0

def threshold(g):
    sep=separators(g)
    d=len(g)-1
    T=2
    prev=(0,0,1)
    for j,(s,n,den) in enumerate(sep,1):
        ps,pn,pd=prev
        assert s>=ps and (s>ps or pn*den<n*pd)
        while pn*den >= n*pd*T**(s-ps): T*=2
        prev=(s,n,den)
        h=sum((c * ((-n)**k * den**(d-k))) << (B*s*k) for k,c in enumerate(g))
        p=decode(-h if j&1 else h)
        while not cert(p,T): T*=2
    return T,sep

start=monotonic()
for u,v in [(1,1),(1,2),(2,1),(1,3),(3,1)]:
    hist=Counter()
    worst=(0,None,None)
    for key,g in encoded(u,v):
        T,sep=threshold(g)
        hist[T]+=1
        if T>worst[0]: worst=T,key,sep
    print("rates",u,v,"all-t>=T certificate thresholds",sorted(hist.items()),
          "worst",worst,"seconds",round(monotonic()-start,1),flush=True)
```
