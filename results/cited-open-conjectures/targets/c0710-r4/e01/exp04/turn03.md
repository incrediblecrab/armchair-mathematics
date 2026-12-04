```python
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from sympy import factorint, primerange

H = 10**80
old = [(1,1),(13,1),(37,2),(1163,84),(13187,1365),(14639,10166),
       (43199,418),(58561,693),(1182961,337292),(23343587,1345513),
       (76235039,160105),(2170741163,86016872),(5681923199,1865978877),
       (15103250677,1674114320),(83900329439,1855167149),
       (340645974227,17251436643),(354757605373,13060102003),
       (321361375439,571685573256),(66779521082437,6465626771350),
       (479539790163323,75073960484166),(843580091108123,69136298703194)]

# Ordinary rational group law on y²=x(x+30)(x+90).
def pt(x,y): return F(x),F(y)
def neg(P): return (P[0],-P[1]) if P is not None else None
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    m=(3*x*x+240*x+2700)/(2*y) if x==z else (w-y)/(z-x)
    u=m*m-120-x-z
    return u,m*(x-u)-y

def height(P):
    return 1 if P is None else max(abs(P[0].numerator),P[0].denominator)

G,J,T0=pt(60,900),pt(270,5400),pt(0,0)
def seq(P,n):
    t=None
    arr=[t]
    for _ in range(n):
        t=add(t,P)
        arr.append(t)
    return {i:(arr[i] if i>=0 else neg(arr[-i])) for i in range(-n,n+1)}

# Enumerate possible 2-descent squareclasses of positive x. All odd
# valuations in x, x+30, x+90 away from 2,3,5 are excluded by their
# product being square and their differences having no other primes.
ds=[1,2,3,5,6,10,15,30]
classes={(d,e,d*e//gcd(d,e)**2) for d in ds for e in ds}
for p,m in [(2,512),(3,243),(5,625)]:
    qr={i*i%m for i in range(m)}
    sets={d:{d*q%m for q in qr} for d in ds}
    def possible(t):
        d,e,f=t
        # If p divides the square-root denominator then the three unit
        # numerators have the same local squareclass, hence all are squares.
        if all(z%p and z%m in qr for z in t): return True
        return any((i+30)%m in sets[e] and (i+90)%m in sets[f] for i in sets[d])
    classes={t for t in classes if possible(t)}
def sf(x):
    z=x.numerator*x.denominator
    return int(__import__("math").prod(p for p,e in factorint(z).items() if e%2))
def cl(P):
    if P is None: return (1,1,1)
    if P==T0: return (3,30,10)
    return tuple(sf(P[0]+j) for j in (0,30,90))
reps={}
for m,n,j in product(range(2),repeat=3):
    R=add(add(G if m else None,J if n else None),T0 if j else None)
    reps[cl(R)]=(R,(m,n,j))
print("locally possible classes:", sorted(classes), "represented:",sorted(reps),flush=True)
assert classes==reps.keys()

# Hx(P)=max(numerator,denominator) of x in lowest terms.
# Completeness of the lift: equal 2-descent classes imply R-T=2P;
# R+T is also a double. Pick the sign giving the smaller x-height.
# The x-coordinates of R+T,R-T have product (xz-2700)^2/(x-z)^2
# and sum 2*((x+z)*(xz+2700)+240*xz)/(x-z)^2, x=x(R), z=x(T).
# The primitive coefficients of their quadratic bound the product
# of their heights (both x-coordinates are nonnegative). Thus the
# smaller height is <=2701*Hx(R)*Hx(T); infinity has height 1.
# A half P can be chosen on the identity component by adding rational
# 2-torsion. Write x(P)=U/V², y(P)=W/V³. The doubling numerator and
# denominator are (U²-2700V⁴)^2 and (2VW)^2. The unsquared gcd divides
# 10800 by the cancellation bound from turn 2. For x<=30 or x>=90
# the first unsquared term in absolute value is >=Hx(P)^2/5; between
# them the second is >=Hx(P)^2/5. Hence Hx(P)^4<=54000²*Hx(2P).
C=54000**2*2701*max(height(R) for R,_ in reps.values())
L0=10**6
target=isqrt(48600*H)
levels=[target]
while levels[-1]>L0:
    t=isqrt(isqrt(C*levels[-1]))+1
    assert t<levels[-1]
    levels.append(t)
print("x-height lift levels:", levels[::-1],flush=True)

# For a positive R of height <= L0 the associated reduced b,c are
# <=2701*L0² < 10^16, so the turn-2 list covers this base case.
base={None,T0}
for b,c in old:
    s,t=isqrt(b*b+120*c*c),isqrt(b*b+360*c*c)
    for x in [F((b+s)*(b+t),4*c*c),F((b-s)*(b-t),4*c*c)]:
        y2=x*(x+30)*(x+90)
        y=F(isqrt(y2.numerator),isqrt(y2.denominator))
        assert y*y==y2
        for R in [(x,y),(x,-y)]:
            if height(R)<=levels[-1]: base.add(R)
# Identify small points by short integer labels solely to make the large
# search reproducible; equality to 'base' is checked, not assumed.
points={}
for m,A in seq(G,8).items():
    for n,B in seq(J,8).items():
        S=add(A,B)
        for j,R in enumerate([S,add(S,T0)]):
            if R in base: points[R]=(m,n,j)
assert set(points)==base
for L in levels[-2::-1]:
    expanded={}
    for S,(m,n,j) in points.items():
        D=add(S,S)
        for T,(u,v,w) in reps.values():
            for sig in (-1,1):
                R=add(D,T if sig==1 else neg(T))
                if height(R)<=L:
                    expanded[R]=(2*m+sig*u,2*n+sig*v,w)
    points=expanded
    print("height level",L,"points",len(points),flush=True)

pairs={}
for P,label in points.items():
    if P is None or P==T0: continue
    x,y=P
    ratio=abs((x*x-2700)/y)
    b,c=ratio.numerator,ratio.denominator
    if max(b,c)>H: continue
    assert all(isqrt(b*b+i*c*c)**2==b*b+i*c*c for i in (120,360))
    pairs[b,c]=label
ordered=sorted(pairs,key=lambda p:(max(p),p))
assert [p for p in ordered if max(p)<=10**16]==old
print("complete height bound",H,"three-anchor count",len(pairs),
      "max |m|,|n|",tuple(max(abs(v[i]) for v in pairs.values()) for i in [0,1]))
print("largest three-anchor pair:",ordered[-1],flush=True)

# Bound k worth testing, uniformly, without factoring b²-c² at height 10^80.
# gcd(b,120c)=1 follows from the first two anchors mod 8,3²,5²
# (for even b, use mod 16 or divide by 4 and use mod 8).
# Modulo q there are exactly 16*M roots, M=2^omega(prime-to-30 part of c).
# Their interval has length <=(30k+1)c. If c>=2 then M/c<=1/2.
# Thus count <=16M+2k+1/15, whereas the benchmark is >=4k+1
# (its root limit is >=12k+1). For k>=8M no strict win is possible.
# For c=1 the root set is 4 classes mod 30; the span is <=30k.
primes=list(primerange(7,100001))
def kcap(c):
    for p in (2,3,5):
        while c%p==0: c//=p
    t=0
    for p in primes:
        if c==1: break
        if p*p>c:
            t+=1; c=1; break
        if c%p==0:
            t+=1
            while c%p==0: c//=p
    while c>=100001:
        t+=1; c//=100001
    return 8*(1<<t)-1
caps=[kcap(c) for b,c in ordered if c>1]
print("necessary k search, crude maxima and total:",max(caps),sum(caps),flush=True)

# Wheel on k, then exact square tests. A block starts at a multiple of
# period only for the first wheel element; rotate each other mask.
W=32768
mods=list(primerange(7,108))
qr={p:{i*i%p for i in range(p)} for p in mods}
rep={p:((1<<(p*((W+2*p)//p)))-1)//((1<<p)-1) for p in mods}
hits=[]
for b,c in ordered:
    if c==1: continue
    K=kcap(c)
    sieves=[]
    for p in mods:
        a,cc=b*b%p,c*c%p
        allowed=[j for j in range(p)
                 if all((a+cc*((30*j+d)**2-1))%p in qr[p] for d in (-1,1))]
        if len(allowed)<p:
            pat=sum(1<<j for j in allowed)*rep[p]
            sieves.append((len(allowed)/p,p,pat))
    sieves.sort()
    for lo in range(3,K+1,W):
        bits=(1<<min(W,K-lo+1))-1
        for _,p,pat in sieves:
            bits &= pat>>(lo%p)
            if not bits: break
        while bits:
            bit=bits&-bits; bits^=bit; k=lo+bit.bit_length()-1
            ends=[b*b+c*c*((30*k+d)**2-1) for d in (-1,1)]
            if all(isqrt(z)**2==z for z in ends):
                hits.append((b,c,k))
print("nonseed five-anchor hits with c>=2 at potentially winning k:",hits)
```
