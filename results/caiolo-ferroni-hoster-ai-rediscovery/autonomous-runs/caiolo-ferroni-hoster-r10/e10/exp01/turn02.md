```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb, floor, log2, sqrt, lcm
from collections import Counter
import numpy as np

N = 30
X = 1 << 192  # Every H coefficient is <= 2^30 * 30! by Theorem 4.9.
D = [(-1)**k * ((X**(k+1)-1)//(X-1)) for k in range(N+1)]
V = [(-X)**k for k in range(N+1)]
FB = [1]
for k in range(1,N+1):
    FB.append(-sum(comb(k,i)*FB[i]*D[k-i] for i in range(k)))

@cache
def row(st,j,s):
    if not st: return FB[s] if j==0 else 0
    m,r=st[-1]
    prev=st[:-1]
    m0,r0=prev[-1] if prev else (0,0)
    if j<r:
        return sum(comb(m-m0,h)*row(prev,j-h,s+h)
                   for h in range(max(0,j-r0),min(j,m-m0)+1))
    assert j==r
    if r+s==0: return 1
    return -sum(comb(s,h)*row(st,i,h)*D[r+s-i-h]
                for i in range(r+1) for h in range(s+1) if (i,h)!=(r,s))

@cache
def nested(n,l,p):
    st=()
    if p: st+=((n-p,n-p-1),)
    if l: st+=((n-l,n-l-2),)
    m,r0=st[-1] if st else (0,0)
    r=n-4
    H=sum((V[r-j]-D[r-j])*sum(comb(n-m,h)*row(st,j-h,h)
          for h in range(max(0,j-r0),min(n-m,j)+1)) for j in range(r))
    coef=[H//X**j % X for j in range(r)]
    assert H//X**r==0 and coef==coef[::-1]
    g=[]
    for j in range((r-1)//2+1):
        g.append(coef[j]-sum(v*comb(r-1-2*k,j-k) for k,v in enumerate(g)))
    return tuple(g)

@cache
def cuts(n):
    if n==14: return (Fraction(0),Fraction(-7,1024),Fraction(-11,128),Fraction(-1,2),None)
    g=nested(n,0,0)
    roots=np.roots([float(v)/g[-1] for v in reversed(g)])
    assert all(abs(z.imag)<1e-10 and z.real<0 for z in roots)
    a=sorted(-z.real for z in roots)
    out=[Fraction(0)]
    for x,y in zip(a,a[1:]):
        z=sqrt(x*y); step=Fraction(2)**(floor(log2(z))-5)
        out.append(-round(z/float(step))*step)
    return (*out,None)

@cache
def val(n,l,p,k):
    g=nested(n,l,p); t=cuts(n)[k]; d=len(g)-1
    if t is None: return g[-1]
    return (-1)**k*sum(v*t.numerator**j*t.denominator**(d-j) for j,v in enumerate(g))

# Aggregate all placements at fixed (c,a,b), including all binary optional joins.
# Work in one signed separator coordinate. C is the baseline if all off-L
# pairs are ordinary loose lines, before optional joins.
# An internal line of size l>=3 costs T(l,p), taking its incidence with
# the covering plane p into account. A forced/optional mixed plane has
# increment J(i,j), with i,j its numbers of exclusive points.
@cache
def T(n,l,p,k):
    if l==2: return 0
    return val(n,l,p,k)-val(n,0,p,k)

@cache
def J(n,i,j,forced,k):
    if i>j: return J(n,j,i,forced,k)
    p=i+j+forced
    if forced and i==1: return 0
    Q=val(n,0,p,k)-val(n,0,0,k)
    w=Q
    for l in (i+forced,j+forced):
        if l>=3: w+=val(n,l,p,k)-val(n,l,0,k)-Q
    return w

S=2*lcm(*range(1,N+1))

@cache
def charge(n,i,opp,forced,k):
    # For one line, disjoint neighbor bodies have total size <= opp.
    # Return a lower bound scaled by S, using integers only.
    v=min([0]+[J(n,i,j,forced,k)*(S//j) for j in range(1 if forced else 2,opp+1)])
    return opp*v

@cache
def sidebound(n,m,opp,c,k,t_o,t_f):
    # t_o,t_f in {0,1,2}: charge that many halves of all optional/forced
    # costs to this side. Each exclusive pair is on exactly one line.
    if m<2: return 0
    p=c+m
    rate=None
    for i in range(2,m+1):
        pair=comb(i,2)
        wo=S*T(n,i,p,k)+(t_o*charge(n,i,opp,0,k))//2
        wf=S*T(n,i+1,p,k)+(t_f*charge(n,i,opp,1,k))//2
        z=min(wo,wf)//pair
        rate=z if rate is None else min(rate,z)
    return comb(m,2)*rate

def bound(n,a,b,c,k):
    U=val(n,0,0,k)
    base=val(n,0,c+a,k)+val(n,0,c+b,k)-U
    if c>=3:
        # Count L once globally but include its incidences in BOTH planes.
        base+=T(n,c,c+a,k)+T(n,c,c+b,k)-(val(n,c,0,k)-U)
    best=None
    for u,v in ((2,2),(0,0),(2,0),(0,2),(1,1),(2,1),(1,2),(1,0),(0,1)):
        z=S*base+sidebound(n,a,b,c,k,u,v)+sidebound(n,b,a,c,k,2-u,2-v)
        if z>0: return z
        best=z if best is None else max(best,z)
    return best

# Independent actual-dual-flats check of the asymmetric minimizer from turn 1.
n=14; E=(1<<n)-1; L=(1<<12)|(1<<13)
A=((1<<8)-1)|L; B=(15<<8)|L
looseA=[127,129,136,144,160,192]; looseB=[v<<8 for v in (7,9,12)]
def branches(m,offset,seeds):
    occupied=0; out=[]
    for v in seeds:
        assert not occupied&v
        out.append(v<<offset); occupied|=v
    return out+[1<<(i+offset) for i in range(m) if not occupied>>i&1]
sa=[branches(8,0,[130]),branches(8,0,[132])]
sb=[branches(4,8,[]),branches(4,8,[10])]
lines={L,*looseA,*looseB}
for q in range(2):
    lines.update((1<<(12+q))|v for v in [*sa[q],*sb[q]])
lines.update((1<<i)|(1<<j) for i in range(8) for j in range(8,12))
def direct(joins):
    planes={A,B}
    for q in range(2):
        planes.update((1<<(12+q))|v|w for v in sa[q] for w in sb[q])
    for i,j in joins: planes.add(looseA[i]|looseB[j])
    for i,v in enumerate(looseA):
        for j in range(8,12):
            if not any(k==i and looseB[h]>>j&1 for k,h in joins):
                planes.add(v|(1<<j))
    for j,w in enumerate(looseB):
        for i in range(8):
            if not any(h==j and looseA[k]>>i&1 for k,h in joins):
                planes.add(w|(1<<i))
    for i,j in combinations(range(n),2):
        u=(1<<i)|(1<<j)
        assert sum(u&v==u for v in lines)==1
    for i,j,k in combinations(range(n),3):
        u=(1<<i)|(1<<j)|(1<<k)
        if not any(v&u==u for v in lines):
            assert sum(p&u==u for p in planes)==1
    assert all(all((p&v).bit_count()<=1 or p&v==v for v in lines) for p in planes)
    rk=[4]*(1<<n)
    for d,flats in ((3,planes),(2,lines),(1,[1<<i for i in range(n)])):
        for f in flats:
            u=f
            while u:
                rk[u]=d; u=(u-1)&f
    rk[0]=0
    nu=[i.bit_count()-r for i,r in enumerate(rk)]
    h={0:1}
    for u in range(1,E+1):
        q=u
        while q:
            e=q&-q; q-=e
            if rk[u^e]!=rk[u]: break
        else:
            d=nu[u]; by=[0]*(d+1); v=(u-1)&u
            while v:
                if v in h: by[d-nu[v]]+=h[v]
                v=(v-1)&u
            by[d]+=1
            h[u]=V[d]-sum(D[i]*s for i,s in enumerate(by))
    r=n-4; H=h[E]; coef=[H//X**i%X for i in range(r)]
    assert H//X**r==0 and coef==coef[::-1]
    g=[]
    for i in range((r-1)//2+1):
        g.append(coef[i]-sum(v*comb(r-1-2*k,i-k) for k,v in enumerate(g)))
    return len(planes),len(h),tuple(g)
print("actual flats baseline/joined",direct([]),direct([(0,0),(1,2),(2,1)]),flush=True)

total=Counter(); bad=[]
for n in range(14,31):
    stats=Counter()
    for c in range(2,n-1):
        for b in range(1,(n-c)//2+1):
            a=n-b-c; good=True
            for k in range(len(cuts(n))):
                z=bound(n,a,b,c,k)
                stats["signs"]+=1
                if z<=0:
                    good=False; bad.append((n,c,a,b,k)); stats["weak"]+=1
            stats["profiles"]+=1; stats["certified"]+=good
    total.update(stats)
    print(n,dict(stats),flush=True)
print("TOTAL",dict(total),"first unresolved signatures",bad[:30])
```
