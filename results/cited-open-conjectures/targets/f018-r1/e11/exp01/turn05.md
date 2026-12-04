```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial, prod
from random import Random

# The shared binomial pins BOTH exceptional counts for each monomial of H.
# Test an all-powers interior criterion using the resulting factorial kernel.
O=(0,)*5
u,v,s,t,e=[tuple(int(i==j) for i in range(5)) for j in range(5)]
def add(*xs): return tuple(map(sum,zip(*xs)))
J=(s,add(s,e),t)
bases=((O,u,v),(O,e,v,add(e,v),*(add(u,j) for j in J)),
       (v,add(e,v),*J,*(add(u,j) for j in J)),(O,v,add(u,s),add(u,t)))
@cache
def layers(hp):
    H={O:1}
    for power,base in zip(hp,bases):
        for _ in range(power):
            out=defaultdict(int)
            for x,coef in H.items():
                for y in base: out[add(x,y)]+=coef
            H=out
    groups=defaultdict(list)
    for h,coef in H.items(): groups[sum(h[1:4])].append((h,coef))
    return groups

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@cache
def factratio(x,d):
    assert x+d>=0
    return Q(prod(range(x+1,x+d+1))) if d>=0 else Q(1,prod(range(x+d+1,x+1)))

def experiment(hp,x,j,direct=False):
    A,B,c,F=hp
    G=A+B+F
    degree=c+j
    a,b,k,f,h,l,y,z=x
    assert min(x)>0 and k+l==y+z and 0<j<G
    m,n,i=a+b+k,f+h+l,f+h+y
    load=(a,z,degree+a+b+f+h,l,f+m+n-i)
    groups=layers(hp)
    tilts=(Q(a,b),Q(k*z,(k+l)*b),Q(l*y,(k+l)*h),Q(f,h))
    lam=Q((k+l)*b*h,k*f*y)
    @cache
    def tilt(au,bv,dt,fe):
        return prod(t**k for t,k in zip(tilts,(au,bv,dt,fe)))
    exact=[]
    proxy=[]
    emin=[]
    emax=[]
    for o in (-1,0,1):
        tot=tproxy=0
        low=high=None
        for (au,bv,gs,dt,fe),hc in groups[degree+o]:
            shifts=(-au,bv+au-o,o-bv,o-fe,dt+fe-o,-dt,o-dt,-bv)
            top=o-bv-dt
            approx=tilt(au,bv,dt,fe)*lam**o
            if any(xx+d<0 for xx,d in zip(x,shifts)) or k+l+top<0:
                weight=Q(0)
            else:
                weight=factratio(k+l,top)/prod(factratio(xx,d) for xx,d in zip(x,shifts))
            res=weight/approx
            low=res if low is None else min(low,res)
            high=res if high is None else max(high,res)
            tot+=hc*weight
            tproxy+=hc*approx
        exact.append(tot)
        proxy.append(tproxy)
        emin.append(low)
        emax.append(high)
    # Independent evaluation of the proxy without expanding H.
    powers=[Q(1)]
    for hpwr,base in zip(hp,bases):
        z0=z1=Q(0)
        for au,bv,gs,dt,fe in base:
            weight=tilt(au,bv,dt,fe)
            if bv+gs+dt: z1+=weight
            else: z0+=weight
        for _ in range(hpwr):
            powers=[z0*(powers[k] if k<len(powers) else 0)
                    +z1*(powers[k-1] if k else 0) for k in range(len(powers)+1)]
    assert proxy==[lam**o*powers[degree+o] for o in (-1,0,1)]
    if not exact[0]*exact[2]: return None
    ratio=exact[1]**2/(exact[0]*exact[2])
    if ratio<1:
        shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
                (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
        pp=(A,m,n,B,c,F)
        I,U,V,S,T,E=[z+sum(p*d[k] for p,d in zip(pp,shifts))
                     for k,z in enumerate((i,*load))]
        mult=Q(factorial(m)*factorial(n)*factorial(k+l),prod(map(factorial,x)))
        print("FULL REVERSAL",pp,(U,I+V,-U-V+T,S,E-S-T,T),
              [v*mult for v in exact],flush=True)
        raise SystemExit
    newton=Q((j+1)*(G-j+1),j*(G-j))
    envelope=newton*emin[1]**2/(emax[0]*emax[2])
    assert ratio>=envelope
    if direct:
        # Direct w allocation in (w+Y)^m(Jw+X)^n, no shared-binomial expansion.
        K0=Q(factorial(m)*factorial(n)*factorial(k+l),prod(map(factorial,x)))
        for o,normalized in zip((-1,0,1),exact):
            val=0
            aa,bb,gg,dd,ff=load
            for (ah,bh,gh,dh,fh),hc in groups[degree+o]:
                for Ycount in range(max(0,m-i-o),min(m,m+n-i-o)+1):
                    Jcount=i+o-m+Ycount
                    vb=bb-bh-(n-Jcount)
                    tb=dd-dh-(n-Jcount)
                    if gg-gh!=Ycount-vb+Jcount-tb: continue
                    val+=hc*C(m,Ycount)*C(n,Jcount)*C(Ycount,vb)*C(Ycount-vb,aa-ah)*C(Jcount,tb)*C(Jcount-tb,ff-fh-Ycount-n+Jcount)
            assert normalized*K0==val,(hp,x,o,normalized*K0,val)
    # For |d|<=D, 1 <= (x+d)!/(x! x^d) <= (1-D/min(x))^(-D).
    # Eight denominator factorials, one numerator. Thus the loss against
    # the proxy Newton ratio in the determinant is at most exponent 18D.
    D=sum(hp)+1
    K=min(x)
    crude=Q(0) if K<=D else newton*Q(K-D,K)**(18*D)
    assert ratio>=crude
    if K>=18*D*D*(G+1):
        assert crude>1
    return ratio,envelope,crude,(m,n,i,load)

rng=Random(3102606)
for hp in ((1,1,2,1),(3,2,1,2),(2,3,2,1)):
    G=hp[0]+hp[1]+hp[3]
    D=sum(hp)+1
    print("H powers",hp,"uniform sufficient minimum",18*D**2*(G+1),flush=True)
    for scale,draws in ((2,8),(10,8),(80,6),(18*D**2*(G+1),3)):
        passed=Counter()
        worst=None
        for rep in range(draws):
            x=[rng.randint(scale,2*scale) for _ in range(6)]
            cw=rng.randint(scale,x[2]+x[5]-scale)
            x.extend((cw,x[2]+x[5]-cw))
            out=experiment(hp,tuple(x),rng.randrange(1,G),direct=(scale==2))
            if out is None: continue
            ratio,env,crude,details=out
            passed["full positive triples"]+=1
            passed["tight envelope proves"]+=env>=1
            passed["uniform bound proves"]+=crude>=1
            if worst is None or ratio<worst[0]: worst=ratio,details
        print("scale",scale,dict(passed),"minimum exact ratio",worst,flush=True)
```


