```python
from math import comb, factorial
from functools import lru_cache
from collections import Counter
from fractions import Fraction

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Multiply the actual six-variable numerators, retaining c (lowest digit).
base = 64
unit = {ch:base**j for j,ch in enumerate("cabdef")}
def pack(term):
    return sum(unit[ch] for ch in term)
P = list(map(pack,("bc","be","ad","cd")))
Q = list(map(pack,("bef","ac","adf","cc","cdf")))
R = list(map(pack,("bef","cef","ac","adf","ace")))
def mul(poly,terms):
    out = {}
    for u in terms:
        for p,v in poly.items():
            n=p+u
            out[n]=out.get(n,0)+v
    return out

# Two private blocks of sizes x,y and a shared block of size h.
# An avoider on x+h misses z positions; the avoider on y+h misses s.
# Choose k positions missed by both (including positions outside an avoider's block).
def configurations(x,y,h,z,s,k):
    if min(x,y,h,z,s,k)<0 or z>x+h or s>y+h or k>min(x+s,y+z):
        return 0,"empty"
    lam=s+z-h
    if lam>=0:
        n=sum(C(lam,k-j)*C(h,j)*C(y+h-j,s)*C(x+h-j,z)
              for j in range(min(k,h)+1))
        return n,"intersection"
    side="marked-x"
    if y+z<x:
        x,y,z,s=y,x,s,z
        side="marked-y"
    assert y+z>=x and y+h>=k
    n=sum(C(y+h-k,y+h-s-j)*C(x,j)*C(x+h-j,z-j)*C(y+z-j,k-j)
          for j in range(min(k,x,z)+1))
    return n,side

for r,s,t in [(3,2,2),(4,4,5),(5,3,8),(3,2,12)]:
    poly={0:1}
    for terms,power in [(P,r),(Q,s),(R,t)]:
        for _ in range(power):
            poly=mul(poly,terms)
    assert sum(poly.values())==4**r*5**(s+t)
    fibers={p//base for p in poly}
    charts=Counter()
    triples=bad_lc=bad_um=gaps=0
    best=None
    for fiber in fibers:
        A,B,D,E,F=[(fiber//base**j)%base for j in range(5)]
        c0=2*(r+s+t)-A-B-D-E
        w=r-B
        h=D-w
        g=F-h
        k=D-F-(A-s-t)
        seq=[]
        for L in range(t+1):
            cp=c0+L
            direct=poly.get(base*fiber+cp,0) if 0<=cp<base else 0
            i=w-F-(A-s-t)-(cp-r-s-t)
            m=t-g-L
            N=m+s-h
            pred=0
            if 0<=i<=r and 0<=g<=t and 0<=m<=t-g and N>=0:
                cfg,chart=configurations(i,N,h,h+w,s,k)
                if cfg:
                    v=C(r,i)*C(t,g)*C(t-g,m)*C(m+s,h)*cfg
                    pred,rem=divmod(v,C(m+s,m))
                    assert rem==0
                    charts[chart]+=1
            assert pred==direct,(r,s,t,A,B,cp,D,E,F,i,m,g,k,w,h,pred,direct)
            seq.append(direct)
        nz=[j for j,v in enumerate(seq) if v]
        gaps+=len(nz)!=nz[-1]-nz[0]+1
        peak=seq.index(max(seq))
        bad_um+=not(all(seq[j]<=seq[j+1] for j in range(peak)) and
                    all(seq[j]>=seq[j+1] for j in range(peak,t)))
        for j in range(1,t):
            u,v,n=seq[j-1:j+2]
            if u*n:
                triples+=1
                bad_lc+=v*v<u*n
                if best is None or v*v*best[1]<best[0]*u*n:
                    best=(v*v,u*n,(A-t,B-r-s,D-r,E-s-t,F-t),
                          c0+j-(r+s+t),(u,v,n))
    print((r,s,t),"nonempty c-slices",len(fibers),"positive-endpoint triples",triples,
          "LC failures, nonunimodal, gapped",(bad_lc,bad_um,gaps),
          "verified coefficients by chart",dict(charts),
          "min ratio",Fraction(best[0],best[1]),"at (off-c,center,triple)",best[2:],flush=True)
```
