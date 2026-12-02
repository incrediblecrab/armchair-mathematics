```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np

# Sharpen the all-mask certificate using pair overlaps among the 3472
# ambient planes that initially retain a single point. Each of these
# planes sees 20 distinct owners. For a pair of meeting (resp. skew)
# binary owners, the four pairs of extras span four lines with one
# (resp. zero) binary points. Those lines lie in 8 (resp. 16) initially
# singleton planes each. Verify the two orbit representatives directly.
def om(x):
    a,b=x%32,x//32
    return b+32*(a^b)
def norm(x):
    return min(x,om(x),x^om(x))
pt=sorted({norm(x) for x in range(1,1024)})
def orth(x,y):
    a,b,c,d=x%32,x//32,y%32,y//32
    return ((((a&c)^(b&d)).bit_count() | ((a&d)^(b&c)^(b&d)).bit_count())&1)==0
hp=[sum(1<<j for j,y in enumerate(pt) if orth(x,y)) for x in pt]
binary=sum(1<<pt.index(i) for i in range(1,32))
sing={f for a,b in combinations(hp,2) if ((f:=a&b)&binary).bit_count()==1}
def spoiled(a,b):
    e=sum(1<<pt.index(norm(a^v)) for v in (om(b),om(b)^b))
    return {f for f in sing if e&f}
s=spoiled(1,2)
assert (len(sing),len(s),len(s&spoiled(1,4)),len(s&spoiled(4,8)))==(3472,448,32,64)

@lru_cache(None)
def facets(f):
    out=set()
    for a,b,c in combinations(range(len(f)),3):
        d=2*(Q(f[c]-f[b],c-b)-Q(f[b]-f[a],b-a))/(c-a)
        e=Q(f[b]-f[a],b-a)-(a+b-1)*d/2
        g=f[a]-a*e-comb(a,2)*d
        if all(g+i*e+comb(i,2)*d<=v for i,v in enumerate(f)):
            out.add((g,e,d))
    return out
def floorceil(v,den):
    return -((-v)//den)
def lower(f,N,T,M):
    # All numbers here fit in int64, including a common denominator
    # per supporting polynomial. Round each lower bound upward.
    from math import lcm
    candidates=[]
    for a,c,d in facets(tuple(f)):
        den=lcm(a.denominator,c.denominator,d.denominator)
        candidates.append(floorceil(int(a*den)*N+int(c*den)*T+int(d*den)*M,den))
    return np.maximum.reduce(candidates)
def balanced(t):
    a,b=divmod(t,31)
    return 31*comb(a,2)+a*b
def spanrange(k):
    pairs=comb(k,2)
    lo=max(balanced(3*k),pairs-56*k,balanced(3*(155-k))-3255+42*k)
    hi=min(pairs,21*k,comb(155-k,2)-3255+42*k,(42*k*k+11*k*(155-k))//310)
    return np.arange(lo,hi+1,dtype=np.int64)
def cert(k):
    n=31+2*k
    pairs=comb(k,2)
    x=spanrange(k)
    def bd(b,values):
        return lower(values,*((3472,112*k,4*(pairs-x)) if b==0 else (2170,56*k,4*x)))
    def score(b,j):
        return 21*n-425*(b+j) if b+j>=2 else 0
    f0=bd(0,[score(0,j) for j in range(6)])
    f1=bd(1,[score(1,j) for j in range(5)])
    dp=1024*(f0+f1+(155-k)*(21*n-1275)+k*(21*n-2125)+1428*n)
    emin=bd(0,[1,0,0,0,0,0])
    emax=-bd(0,[-1,0,0,0,0,0])
    umin=bd(0,[0,1,0,0,0,0])+bd(1,[1,0,0,0,0])
    amin=np.maximum(1024,4096*(n-85)+64*emin)
    amax=4096*(n-85)+64*emax
    wpmax=4096*n-64*umin
    # A singleton plane misses every one of its 20 owners.
    # Its occupancy j has the moments below. Bound its empty count z.
    if k<=1:
        zlo=zhi=np.full_like(x,3472-448*k)
    elif k>135:
        zlo=zhi=np.zeros_like(x)
    else:
        zf=[1]+[0]*min(k,20)
        zlo=lower(zf,3472,448*k,64*pairs-32*x)
        zhi=-lower([-i for i in zf],3472,448*k,64*pairs-32*x)
    bmax=0 if k>91 else 155*(155-k)//(31*k+155)
    rmin=[None,None]
    for b in range(max(0,155-64*k),bmax+1):
        jmax=min(7*b,7*k,k*b)
        jmin=max(0,7*k-7*(155-b),(k-84)*b)
        cap=max(1,min(7,k))
        def corr(J):
            return -2*(wpmax-amin)*(8*b+8*J)+12*b*amin+16*amin*J//cap
        d3=np.maximum(1456,1616*n-115600+20*emin-16*(b+jmax))
        d=dp+np.minimum(corr(jmin),corr(jmax))+4*zlo*d3
        vhi=5712*n-84*umin+4*zhi-2*(14*b+8*jmin+8*((jmin+cap-1)//cap))
        vals=(int(d.min()),int((336*d-5*amax*vhi).min()))
        for i,v in enumerate(vals):
            if rmin[i] is None or v<rmin[i]:
                rmin[i]=v
    return tuple(rmin)
rs=[cert(k) for k in range(156)]
print("smallest all-mask defect bound with overlap correction:",
      min((d,k) for k,(d,_) in enumerate(rs)))
print("normalized test 336D-5 A W13: uncertified k",
      [k for k,(_,v) in enumerate(rs) if v<0])
print("bounds (k, D, 336D-5 A W13):",
      [(k,*rs[k]) for k in (*range(16),20,25,30,35,40,60,100,150,154,155)])
```
