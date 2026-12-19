```python
from math import isqrt
from functools import lru_cache
from collections import Counter

def ceildiv(a,b): return -(-a//b)
def sqrtup(a): return isqrt(a-1)+1
S = 1 << 16

@lru_cache(None)
def path(u,d):
    a,b=1,u
    for _ in range(d): a,b=b,u*b-S*S*a
    return a

def broom(h,k):
    d=h-k-1
    return [-1]+list(range(d))+[0]*k, d

def top_at_most_test(par,x,T2):
    # True is sufficient for strict positive definiteness.
    down=[x]*len(par)
    for i in range(len(par)-1,0,-1):
        if down[i]<=0: return False
        down[par[i]]-=ceildiv(T2,down[i])
    return down[0]>0

def uncertain(par,x,T2):
    down=[x]*len(par)
    term=[0]*len(par)
    for i in range(len(par)-1,0,-1):
        assert down[i]>0
        term[i]=T2//down[i]
        down[par[i]]-=term[i]
    full=down.copy()
    for i in range(1,len(par)):
        up=full[par[i]]+term[i]
        assert up>0
        full[i]-=T2//up
    return [i for i in range(len(par)) if x*full[i]>=2*T2]

stats=Counter()
near=[]
for h in range(15,100):
    B=max((k-1)**(2*h-2*k-1) for k in range(3,h))
    T=1<<(B.bit_length()+60)
    # When r<=2, transfer from a maximum through <=h-1 edges gives
    # p_a^2 >= 1/h^3. Exclude all such branches even at multiplier 5.
    assert B>(5*1024)**2 and (2*1024)**2*B>(5*2049*h**3)**2
    for k in range(2,h-2):
        par,d=broom(h,k)
        b=k+1
        # The long tip yields a comet. For d>=2 every other attachment
        # is at distance <=d-1 from the sole possible maximum (the hub).
        assert d>=2
        # Residual squared norm <=4 and s=1. Hence r^2<=z/S.
        z=ceildiv((b+4)*S+sqrtup(((b-4)**2+4)*S*S),2)
        u=sqrtup(z*S)
        an,ad=1,h
        if b>4: an,ad=(b-4)**2,2*((b-4)**2+1)
        num=2*an*S**(2*(d-1)+1)
        den=ad*(u+S//1024)*path(u,d-1)**2
        stats["brooms"]+=1
        if num*num*B>25*den*den: continue
        stats["reroot"]+=1
        lo,hi=0,(b+1)*T
        while hi-lo>1:
            m=(lo+hi)//2
            if top_at_most_test(par,m,T*T): hi=m
            else: lo=m
        for c in (3,5):
            x=hi+1+isqrt(c*c*T*T//B)
            V=[i for i in uncertain(par,x,T*T) if i!=d]
            if V: near.append((c,h,k,V))
print("off-tip broom check",dict(stats),"unresolved at 3 and 5",near[:100],
      "total unresolved groups",len(near),flush=True)

def rootfloor(par,weights,T):
    # Bottom-up leading-minor test, no rounding. Each pivot scaled by T
    # is N_i/D_i; all must be strictly positive for x/T > spectral radius.
    def above(x):
        N=[x]*len(par); D=[1]*len(par)
        for i in range(len(par)-1,0,-1):
            if N[i]<=0: return False
            a=par[i]
            N[a]=N[a]*N[i]-T*T*weights[i]*D[a]*D[i]
            D[a]*=N[i]
        return N[0]>0
    lo,hi=0,len(par)*T
    while hi-lo>1:
        m=(lo+hi)//2
        if above(m): hi=m
        else: lo=m
    return lo

def gap_bounds(par,a,T):
    w=[1]*len(par)
    r=rootfloor(par,w,T)
    R=rootfloor(par+[a],w+[2],T)
    return R-r-1,R-r+1

h=16
T=1<<108
bench=[]
for k in range(h):
    par,d=broom(h,k)
    lo,hi=gap_bounds(par,d,T)
    bench.append((lo,hi,k))
bench.sort()
assert bench[0][1]<bench[1][0]
lo0,hi0,k0=bench[0]
par,d=broom(15,6)
assert d==8 and len(par)==15
par.append(9)
lo,hi=gap_bounds(par,8,T)
print("n=33 comet k and gap times 2^108",k0,(lo0,hi0),
      "runner-up k",bench[1][2])
print("n=33 extra pendant path, gap times 2^108",(lo,hi),
      "ratio times 10^9",(lo*10**9//hi0,ceildiv(hi*10**9,lo0)))
```
