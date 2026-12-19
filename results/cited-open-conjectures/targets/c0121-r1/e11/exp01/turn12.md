```python
from collections import defaultdict
from functools import cache
from itertools import product
from fractions import Fraction
from math import comb
from time import monotonic

# Independent coefficient extraction in the entire 14-gon: no split at z,
# endpoint allocations, previous half-expansions, or proportional-row folding.
record=((0,2),(2,4),(2,7),(4,6),(4,7),(0,8),(8,13),(10,12),(8,12),(8,10),(0,7))
base=((1,13),(3,11),(5,9),(5,9),(9,11),(7,9))
PS=((1,11),(3,13)); QS=((3,9),(5,11))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
def fullarc(T):
    n=len(T);zero=(0,)*n;basis={e:j for j,e in enumerate(T)}
    def mul(f,g):
        ans=defaultdict(int)
        for x,a in f.items():
            for y,b in g.items():ans[tuple(u+v for u,v in zip(x,y))]+=a*b
        return ans
    @cache
    def arc(e):
        a,b=e
        if b==a+1 or e==(0,13):return {zero:1}
        if e in basis:
            j=basis[e]
            return {tuple(int(i==j) for i in range(n)):1}
        # Deliberately do not prefer the bridge when applying Ptolemy.
        f=next(s for s in T if cross(e,s))
        w,x,y,z=sorted(e+f)
        ans=mul(arc((w,x)),arc((y,z)))
        for k,v in mul(arc((w,z)),arc((x,y))).items():ans[k]+=v
        j=basis[f]
        return {k[:j]+(k[j]-1,)+k[j+1:]:v for k,v in ans.items()}
    return arc

def direct(T,fac,axis,fixed):
    t0=monotonic()
    assert len(set(T))==11 and not any(cross(e,f) for e,f in product(T,T))
    assert not any(cross(e,f) for e,f in product(fac,fac))
    arc=fullarc(T); polys=[arc(e) for e in fac]
    # Subtract each factor's componentwise minima. In the fixed coordinates
    # all intermediate exponents now increase, so suffix bounds safely prune.
    d=len(T)-1
    pos=[i for i in range(len(T)) if i!=axis]
    mins=[[min(k[i] for k in f) for i in range(len(T))] for f in polys]
    need=[v-sum(t[i] for t in mins) for i,v in zip(pos,fixed)]
    assert min(need)>=0
    zshift=sum(t[axis] for t in mins)
    mass=1
    for f in polys:mass*=sum(f.values())
    bits=mass.bit_length()
    guard=sum(128<<(8*i) for i in range(d))
    def pack(v):return sum(x<<(8*i) for i,x in enumerate(v))
    goal=pack(need);terms=[]
    for f,t in zip(polys,mins):
        bound=[max(k[i]-t[i] for k in f) for i in pos]
        g=defaultdict(int)
        for k,c in f.items():
            off=[k[i]-t[i] for i in pos]
            if any(x>y for x,y in zip(off,need)):continue
            g[pack(off)]+=c<<((k[axis]-t[axis])*bits)
        terms.append((g,bound))
    assert all(sum(b[j] for g,b in terms)<128 for j in range(d))
    # Do restrictive factors first. Neither time nor the grouping order
    # affects the exact calculation.
    terms.sort(key=lambda t:len(t[0]))
    rem=[sum(b[j] for g,b in terms) for j in range(d)]
    acc={0:1};peak=0
    for g,b in terms:
        rem=[x-y for x,y in zip(rem,b)]
        lower=pack([max(0,x-y) for x,y in zip(need,rem)])
        new=defaultdict(int)
        for k,x in acc.items():
            for l,y in g.items():
                h=k+l
                if (guard+goal-h)&guard!=guard or (guard+h-lower)&guard!=guard:continue
                new[h]+=x*y
        acc=new;peak=max(peak,len(acc))
    assert set(acc)=={goal}
    x=acc[goal];v=[];mask=(1<<bits)-1
    while x:v.append(x&mask);x>>=bits
    lo=next(i for i,y in enumerate(v) if y)
    v=tuple(v[lo:]);rat=min((Fraction(m*m,l*r) for l,m,r in zip(v,v[1:],v[2:]) if l*r),default=None)
    print("Direct:",T[axis],"off",fixed,"q0",lo+zshift,"coeffs",v,"min",rat,"peak DP keys",peak,"s",round(monotonic()-t0,3),flush=True)
    return lo+zshift,v,rat

def reflect(T):return tuple(tuple(sorted(((-i)%14,(-j)%14))) for i,j in T)
assert tuple(0 if i%2!=j%2 else 1 for i,j in record)==(1,1,0,1,0,1,0,1,1,1,0)
def check(T,p,q,a,b,j,k,expected):
    got=direct(T,base+(p,)*a+(q,)*b,j,k)
    assert got==expected,(got,expected)
check(record,PS[0],QS[0],0,0,10,(-1,1,-1,-2,0,-2,-1,-2,1,-1),
      (0,(52,12,1),Fraction(36,13)))
check(record,PS[0],QS[0],4,4,10,(3,-5,-4,-2,4,-7,-3,-6,4,-1),
      (-3,(2646000,2101140,472380,14040,180),Fraction(18252,7873)))
check(record,PS[0],QS[1],0,4,4,(-1,-1,1,-6,4,-4,-3,-3,0,-7),
      (0,tuple(1800*comb(7,i) for i in range(8)),Fraction(5,3)))
TL=((0,6),(1,4),(1,6),(2,4),(4,6))
TR=((0,2),(0,6),(2,4),(2,6),(4,6))
T=TL+reflect(TR)+((0,7),)
check(T,PS[1],QS[0],4,4,10,(-4,-4,-4,-9,6,-4,2,5,-2,-8),
      (-3,(1323000,2306304,426720,35712),Fraction(2822575,1276704)))

print("Recorded seed nonempty rows / strict interior tests, four degree-zero directions:",
      sum((612821453,383577518,475575991,608838893)),
      sum((357703192,704539810,555569848,376110046)))
print("All 132^2 pairs, 38 completed parameter choices, z rows / interior tests:",
      144617403631+9032112158+7305976466+5606981536,
      24734037118+1703136818+1309680541+930843862)
```
