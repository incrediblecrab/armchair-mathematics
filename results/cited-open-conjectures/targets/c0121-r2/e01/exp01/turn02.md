```python
from math import comb
from random import Random
from functools import lru_cache
from time import monotonic

rng = Random(18083858)
names = "abcdef"
W = ((1,0,1,0,0,0), (0,0,1,0,1,0),
     (0,1,0,1,0,0), (0,1,0,0,1,0))
zero = (0,)*6
unit = [tuple(int(i == j) for i in range(6)) for j in range(6)]

def sub(z,w):
    return tuple(a-b for a,b in zip(z,w))

def data(z,r,s,t):
    A,B,C,D,E,F = z
    m = r+s
    N = m+t
    h = A+B+C+E-m
    L = m+C-F
    return ((t,h-L), (h,C), (N-F,D-N+h),
            (r,F-C-B), (s,L-A), (A+B,A))

def slacks(z,r,s,t):
    return z + tuple(x for n,k in data(z,r,s,t) for x in (k,n-k))

base = slacks(zero,0,0,0)
slopes = [sub(slacks(e,0,0,0),base) for e in unit]
trans = [sub(slacks(sub(zero,w),0,0,0),base) for w in W]
spread = tuple(max(col)-min(col) for col in zip(*trans))
print("Support calculation: maximum absolute coordinate slope, shift spreads:",
      max(abs(x) for row in slopes for x in row), spread, flush=True)
assert max(spread) == 1 and all(abs(x)<=1 for row in slopes for x in row)
# Thus each moving integer lower or upper bound differs by at most one
# across shifts. Ignoring empty intervals, their union cannot have a gap.

@lru_cache(maxsize=40000)
def choose(n,k):
    return comb(n,k)

def coeff(z,r,s,t):
    if min(z)<0: return 0
    pairs=data(z,r,s,t)
    if any(k<0 or k>n for n,k in pairs): return 0
    x=1
    for n,k in pairs:
        x*=choose(n,min(k,n-k))
    return x

def pick(n):
    k=rng.randrange(7)
    if k==0: return 0
    if k==1: return n
    if k==2: return min(n,rng.randrange(1,5))
    if k==3: return max(0,n-rng.randrange(1,5))
    return rng.randrange(n+1)

def makepoint(r,s,t):
    m=r+s; N=m+t
    u,v=pick(r),pick(s)
    P=m-u-v
    A=pick(P); B=P-A
    L=A+v
    h=L+pick(t)
    C=pick(h); F=m+C-L
    D=N-h+pick(N-F); E=h+m-P-C
    return tuple(x+y for x,y in zip((A,B,C,D,E,F),rng.choice(W)))

def interval(g,ds):
    lo,hi=-10**9,10**9
    for x,b in zip(g,ds):
        if b==1: lo=max(lo,-x)
        elif b==-1: hi=min(hi,x)
        elif x<0: return None
    return (lo,hi) if lo<=hi else None

def describe(r,s,t,z,j,qs):
    den=(r,s+1,t+1,r+s+t,r+s+1,r+s+t)
    print("powers", (r,s,t), "direction", names[j], "Laurent base", sub(z,den))
    for q in qs:
        zz=list(z); zz[j]+=q
        parts=[coeff(sub(zz,w),r,s,t) for w in W]
        print("Laurent exponent",sub(zz,den),"parts",parts,"sum",sum(parts))
    return

def run():
    start=monotonic()
    counts=[0]*6; triples=[0]*6
    best=[None]*6
    special=[(1,1,512),(1,512,1),(512,1,1),(256,256,256),
             (0,0,1024),(64,3,511),(3,511,64),(511,64,3)]
    it=0; maxpower=0
    while it<24000 and monotonic()-start<225:
        if it%5==0: r,s,t=special[(it//5)%len(special)]
        else:
            cap=rng.choice((16,32,64,128,256,512))
            r,s,t=(pick(cap) for _ in range(3))
        maxpower=max(maxpower,r+s+t)
        z=makepoint(r,s,t)
        gs=[slacks(sub(z,w),r,s,t) for w in W]
        for j,ds in enumerate(slopes):
            iv=[v for g in gs if (v:=interval(g,ds)) is not None]
            lo=min(x for x,y in iv); hi=max(y for x,y in iv)
            assert lo<=0<=hi
            counts[j]+=1
            if hi-lo<2: continue
            if hi-lo<=12: qs=range(lo,hi+1)
            else:
                centers={lo+1,lo+2,hi-1,hi-2,0,(lo+hi)//2,
                         rng.randint(lo+1,hi-1),rng.randint(lo+1,hi-1)}
                qs=sorted({p+d for p in centers for d in (-1,0,1) if lo<=p+d<=hi})
            vals={}
            for q in qs:
                zz=list(z); zz[j]+=q
                vals[q]=sum(coeff(sub(zz,w),r,s,t) for w in W)
                if vals[q]==0:
                    print("GAP"); describe(r,s,t,z,j,(lo,q,hi)); return
            for q,mid in vals.items():
                if q-1 not in vals or q+1 not in vals: continue
                x,y=mid*mid,vals[q-1]*vals[q+1]
                triples[j]+=1
                if x<y:
                    print("LC FAILURE"); describe(r,s,t,z,j,(q-1,q,q+1)); return
                rec=best[j]
                if rec is None or x*rec[1]<y*rec[0]:
                    best[j]=(x,y,(r,s,t),z,q)
        it+=1
    print("instances",it,"maximum total power",maxpower,
          "slices per direction",counts,"tested consecutive positive triples",triples)
    from fractions import Fraction
    for j,(x,y,rst,z,q) in enumerate(best):
        rat=Fraction(x,y)
        print("minimum observed ratio",names[j],str(rat),"powers",rst,
              "middle numerator exponent",tuple(v+q*(i==j) for i,v in enumerate(z)))
run()
```
