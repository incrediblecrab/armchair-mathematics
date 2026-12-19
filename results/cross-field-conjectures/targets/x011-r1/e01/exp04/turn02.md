```python
from math import comb
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

# z is the polar axis; e1,e2,e3 are equatorial trine vectors.
# Axes: z repeated m0 times and (P*z+Q*ej)/D repeated mj times.
# Square j: rotations by multiples of pi/2 of (C*z+S*ej)/L.
# T=2*diag(t,t,1)/(2+t*t). All dot products below are rational.
def circle(h):
    f,e=h.numerator,h.denominator
    return e*e-f*f,2*e*f,e*e+f*f

@lru_cache(None)
def votes(m):
    return tuple((2*j-m,comb(m,j)) for j in range(m+1))

@lru_cache(None)
def classes(ms):
    out=Counter()
    for (x,a),(y,b),(z,c) in product(*(votes(m) for m in ms)):
        s=x+y+z
        out[s,3*min(x,y,z)-s,3*max(x,y,z)-s]+=a*b*c
    assert sum(out.values())==1<<sum(ms)
    return tuple(out.items())

@lru_cache(None)
def tail(m,k):
    lo=max(0,(k+m+1)//2)
    if lo>m:
        return 0,0
    return (sum(w for _,w in votes(m)[lo:]),
            sum(v*w for v,w in votes(m)[lo:]))

def curves(ms,h,t,g):
    P,Q,D=circle(h)
    C,S,L=circle(g)
    f,d=t.numerator,t.denominator
    dirs=sorted(((C,S),(-S,C),(-C,-S),(S,-C)))
    base=0
    jumps=defaultdict(lambda:[0,0])
    for (s,mn,mx),weight in classes(ms):
        hull=[]
        for A,B in dirs:
            a=2*d*A*D
            b=2*d*A*P*s+f*B*Q*(mx if B*Q>=0 else mn)
            if hull and hull[-1][0]==a:
                if hull[-1][1]>=b:
                    continue
                hull.pop()
            while hull:
                u,v,old=hull[-1]
                start=-((b-v)//(a-u))
                if old is None or start>old:
                    break
                hull.pop()
            hull.append((a,b,start if hull else None))
        base+=weight*hull[0][1]
        for (u,v,_),(a,b,k) in zip(hull,hull[1:]):
            jumps[k][0]+=weight*(a-u)
            jumps[k][1]+=weight*(b-v)
    def ratio(m0):
        n=m0+sum(ms)
        total=base*(1<<m0)
        for k,(a,b) in jumps.items():
            w,v=tail(m0,k)
            total+=a*v+b*w
        return F(f*0+d*total, D*L*(2*d*d+f*f)*2*n*comb(n-1,(n-1)//2))
    return ratio

def direct(m0,ms,h,t,g):
    P,Q,D=circle(h)
    C,S,L=circle(g)
    f,d=t.numerator,t.denominator
    total=0
    for (k0,w0),(i,w1),(j,w2),(k,w3) in product(*(votes(m) for m in (m0,)+ms)):
        s=i+j+k
        total+=w0*w1*w2*w3*max(
            2*d*A*(D*k0+P*s)+f*B*Q*(3*x-s)
            for x in (i,j,k) for A,B in ((C,S),(-S,C),(-C,-S),(S,-C)))
    n=m0+sum(ms)
    return F(d*total,D*L*(2*d*d+f*f)*2*n*comb(n-1,(n-1)//2))

for g in (F(-1,4),F(0),F(1,5)):
    for t in (F(1,8),F(2,3)):
        for m0 in (0,1,4,9):
            assert curves((1,2,3),F(3,5),t,g)(m0)==direct(m0,(1,2,3),F(3,5),t,g)

counts=[(1,1,1),(1,1,2),(1,2,2),(1,2,3),(2,2,2),(2,2,4),
        (3,3,3),(1,3,5),(2,4,6),(3,5,7),(4,4,4),(5,5,5)]
mains=(0,1,2,3,4,5,6,7,8,15,16,31,32,63,64,127,128,255,256,1023,1024)
tilts=[F(1,16),F(1,8),F(1,4),F(1,3),F(1,2),F(2,3),F(1)]
angles=[F(0)]+[s*F(1,q) for q in (32,16,8,5,3) for s in (-1,1)]
ts=[F(1,16),F(1,8),F(1,4),F(1,2),F(2,3),F(3,4),F(1)]
best={}
def record(key,R,args):
    if key not in best or R>best[key][0]:
        best[key]=R,args
N=above=equal=0
for ms,h,t,g in product(counts,tilts,ts,angles):
    fun=curves(ms,h,t,g)
    for m in mains:
        n=m+sum(ms)
        if n<4:
            continue
        R=fun(m)
        spec=(m,ms,h,t,g)
        N+=1; above+=R>1; equal+=R==1
        record(t,R,spec)
        if n>=1000:
            record("large",R,spec)
        if abs(g)>=F(1,8) and h>=F(1,4):
            record("tilted",R,spec)
print("square grid: tuples, strict crossings, equalities",N,above,equal)
for key in ts+["large","tilted"]:
    r,spec=best[key]
    if r.denominator.bit_length()>192:
        # Exact directed interval for a ratio with a large denominator.
        v=10**12*r.numerator//r.denominator
        print(key,"ratio in [v,v+1)/10^12, v =",v,"parameters",spec)
    else:
        print(key,r,spec)
```
