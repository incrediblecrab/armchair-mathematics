```python
from pathlib import Path
from itertools import combinations
from math import comb
from fractions import Fraction
from functools import cache

src = r'''
from functools import cache
from fractions import Fraction
from math import comb, factorial
from itertools import combinations

NMAX=72
W=factorial(NMAX).bit_length()+2*NMAX+6
BASE=1<<W
def pack(xs):
    h=0
    for v in reversed(xs): h=(h<<W)+v
    return h
def unpack(h,k):
    xs=[]
    for _ in range(k):
        v=h%(1<<W)
        if v>=BASE//2: v-=BASE
        xs.append(v)
        h=(h-v)>>W
    assert h==0
    return xs

@cache
def bn(n): return tuple(comb(n,i) for i in range(n))
def rank(a,b,c): return min(a+b+c,2+b+c,3+c,4)
@cache
def table(a,b,c):
    r=rank(a,b,c)
    q=a+b+c-r
    i0=sum(v*table(i,b,c)[0] for i,v in enumerate(bn(a)))
    j0=sum(v*table(a,j,c)[1] for j,v in enumerate(bn(b)))
    h=0
    if q and (not a or rank(a-1,b,c)==r) and (not b or rank(a,b-1,c)==r) and (not c or rank(a,b,c-1)==r):
        k0=sum(v*table(a,b,k)[2] for k,v in enumerate(bn(c)))
        s=unpack(i0+j0+k0,q+1)
        u=-1
        coeff=[]
        for i in range(q):
            u+=s[q-i]-s[i]
            coeff.append(u)
        assert coeff==coeff[::-1] and (-1)**q*coeff[0]>0
        h=pack(coeff)
    return h,h+i0,h+i0+j0

@cache
def model(n,l=0,p=0):
    assert n<=NMAX and (not p or l<=p)
    a,b,c=(l,p-l,n-p) if p else (l,0,n-l)
    assert rank(a,b,c)==4
    q=n-4
    h=unpack((-1)**q*table(a,b,c)[0],q)
    g=[]
    for j in range((q-1)//2+1):
        g.append(h[j]-sum(v*comb(q-1-2*i,j-i) for i,v in enumerate(g)))
    assert min(g)>0
    return tuple(g)
def add(*gs): return tuple(map(sum,zip(*gs)))
def sub(f,g): return tuple(x-y for x,y in zip(f,g))
def mul(c,g): return tuple(c*x for x in g)
@cache
def empty(s):
    n=sum(s)
    u=model(n)
    return add(u,*(sub(model(n,l),u) for l in s))
@cache
def delta(n,s):
    p=sum(s)
    dp=sub(model(n,0,p),model(n))
    return add(dp,*(sub(sub(model(n,l,p),model(n,l)),dp) for l in s))
def gamma(s,blocks):
    return add(empty(tuple(sorted(s))),*(delta(sum(s),tuple(sorted(s[i] for i in B))) for B in blocks))
def ev(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.numerator,t.denominator
    h=g[-1]; v=1
    for w in g[-2::-1]:
        v*=b
        h=w*v-a*h
    return h

@cache
def separators(n):
    g=model(n)
    d=len(g)-1
    if n==15:
        out=(Fraction(0),Fraction(15,4096),Fraction(7,128),Fraction(9,32),Fraction(2),None)
    else:
        for step in (8,32,128):
            best=[]
            for e in range(-n-6,13):
                scale=Fraction(2)**e
                for k in range(step,2*step):
                    t=scale*k/step
                    v=ev(g,t)
                    if not v: continue
                    sign=1 if v>0 else -1
                    if not best or best[-1][0]!=sign:
                        best.append((sign,t,0,1))
                    den=ev(g,-t)
                    if abs(v)*best[-1][3]>best[-1][2]*den:
                        best[-1]=(sign,t,abs(v),den)
            if len(best)==d+1: break
        assert len(best)==d+1,(n,d,len(best))
        out=(Fraction(0),*(row[1] for row in best[1:-1]),None)
    assert len(out)==d+1 and all((-1)**j*ev(g,t)>0 for j,t in enumerate(out))
    return out
'''
path=Path("legpack73_v2.py")
if not path.exists():
    with path.open("x") as f: f.write(src)
assert path.read_text()==src
exec(compile(src,str(path),"exec"))

s=(3,3,4,5)
g=gamma(s,[(0,1),(0,3),(1,2),(2,3)])
assert g==(726,1054688,55563078,444454155,640652739,86229531),g
print("matched independent reference:",g,flush=True)
fano=[B for B in combinations(range(7),3) if ((B[0]+1)^(B[1]+1)^(B[2]+1))==0]
ag=[tuple(3*x+(m*x+b)%3 for x in range(3)) for m in range(3) for b in range(3)]
ag.extend(tuple(3*x+y for y in range(3)) for x in range(3))
for name,k,blocks in [('Fano',7,fano),('AG(2,3)',9,ag)]:
    assert len({p for B in blocks for p in combinations(sorted(B),2)})==comb(k,2)
    failures=[]; totals=0; polys=set()
    for lo,hi in [(3,4),(3,6),(4,6)]:
        for mask in range(1<<k):
            s=tuple(hi if mask>>i&1 else lo for i in range(k))
            g=gamma(s,blocks)
            key=sum(s),g
            if key in polys: continue
            polys.add(key)
            for j,t in enumerate(separators(sum(s))):
                totals+=1
                if (-1)**j*ev(g,t)<=0:
                    failures.append((s,j,str(t)))
    print(name,"distinct (n,Gamma)",len(polys),"exact signs",totals,"failed",len(failures),failures[:3],flush=True)
    print("all sizes 3:",gamma((3,)*k,blocks),flush=True)
print("model/cache counts:",model.cache_info(),table.cache_info())
```
