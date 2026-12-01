```python
from functools import cache
from collections import defaultdict
from math import comb, prod
from time import monotonic
from hashlib import sha256

@cache
def B(n,k,t):
    if k < 0 or n < k:
        return 0
    if n == 0:
        return 1
    return (t+k)*B(n-1,k,t)+B(n-1,k-1,t)

def field_spokes(N,q):
    @cache
    def H(h,l,uv,ab,tip):
        r=h+l-tip
        if not r:
            return (1,)
        diff=[0]*(r+2)
        for nt in range(tip,2):
            w=1 if nt else q
            for j in range(1,h+1):
                for k in range(l+1):
                    d=r-(j+k-nt)
                    if d==0:
                        continue
                    sign=1 if d%2 else -1
                    def counts(t):
                        total=B(l,k,t)-ab*B(l-2,k-1,t)
                        hole=ab*B(l-2,k-2,t)
                        return total-hole,hole
                    none=counts(0)
                    both=counts(j*w)
                    for absorbed in (0,1):
                        if j<h and uv and not absorbed:
                            continue
                        for hole in (0,1):
                            v=both[hole]-none[hole] if absorbed else none[hole]
                            if not v:
                                continue
                            c=v*sign*w**(h-j)
                            p=H(j,k,int(j==2 and uv and not absorbed),hole,nt)
                            for i,a in enumerate(p):
                                z=c*a
                                diff[i]+=z
                                diff[i+d+1]-=z
        out=[]
        s=0
        for z in diff[:r+1]:
            s+=z
            out.append(s)
        out[r]+=(-1)**r
        assert out.pop()==0 and out==out[::-1] and min(out)>0
        return tuple(out)
    result=H(2,N,1,1,0)
    H.cache_clear()
    return result

def gamma(H):
    n=len(H)-1
    a=list(H)
    g=[]
    for i in range(n//2+1):
        v=a[i]
        g.append(v)
        for k in range(n-2*i+1):
            a[i+k]-=v*comb(n-2*i,k)
    assert not any(a)
    return g

def dyadic_cert(g):
    # Every sign change at successive exact negative rationals forces
    # a distinct negative root. No isolation or rational PRS is needed
    # when the number of disjoint brackets reaches the degree.
    def sg(num,den):
        v=g[-1]
        power=1
        for a in reversed(g[:-1]):
            power*=den
            v=v*num+a*power
        return (v>0)-(v<0)
    deg=len(g)-1
    for div in (8,32,128):
        signs=[1]
        brackets=[]
        previous=(0,1)
        for e in range(-130,26):
            for i in range(div,2*div):
                a=-i*(1<<max(0,e))
                b=div*(1<<max(0,-e))
                s=sg(a,b)
                if s:
                    if s!=signs[-1]:
                        brackets.append((previous,(a,b)))
                    signs.append(s)
                    previous=(a,b)
        if signs[-1]!=(-1)**deg:
            brackets.append((previous,"-infinity"))
        if len(brackets)==deg:
            return len(brackets),div,brackets[0],brackets[-1]
    return len(brackets),div,None,None

def test(N,q):
    start=monotonic()
    H=field_spokes(N,q)
    def choices(s):
        return prod(s-i for i in range(N))+prod(s-i for i in range(N-1))
    assert H[0]==(-1)**(N+2)*q*(choices(-2*q)-choices(-q))
    g=gamma(H)
    print("computed",N,q,"seconds",round(monotonic()-start,2),
          "H degree",len(H)-1,"H(0)",H[0],
          "SHA256 of comma-separated ascending coefficients",
          sha256(",".join(map(str,H)).encode()).hexdigest(),flush=True)
    ct,div,first,last=dyadic_cert(g)
    print("gamma degree / distinct certified negative zeros",len(g)-1,ct,
          "grid subdivisions",div,"outer brackets",first,last,flush=True)
    if N<5 or ct!=len(g)-1:
        print("gamma ascending",g,flush=True)

for N,q in [(73,73),(73,79),(2,2),(4,3)]:
    test(N,q)
```
