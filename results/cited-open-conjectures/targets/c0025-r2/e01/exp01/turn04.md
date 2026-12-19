```python
from fractions import Fraction as Q
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, lcm

# In the Fischer tower, the transpositions commuting with the base
# transposition (excluding itself) form the previous point action.
# For Fi22 this is PSU6(2) on its 693 singular lines.
# Enumerate GU6(2) classes by (-2)-orbits of roots and partitions.
N = lcm(*(abs((-2)**d-1) for d in range(1,7)))
seen, orbits = set(), []
for a in range(N):
    if a in seen:
        continue
    orbit = []
    x = a
    while x not in seen:
        seen.add(x)
        orbit.append(x)
        x = -2*x % N
    if len(orbit)<=6:
        orbits.append(orbit)

def partitions(n, top):
    if not n:
        yield ()
    for i in range(1,min(top,n)+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest

@lru_cache(None)
def local(d,n):
    out=[]
    for p in partitions(n,n):
        c = Q(2)**(d*sum(sum(i>=j for i in p)**2 for j in range(1,n+1)))
        for m in Counter(p).values():
            for j in range(1,m+1):
                c *= 1-Q(-2)**(-d*j)
        assert c.denominator==1
        z=0
        if d==1 and p:
            s=p.count(1)
            z=(4**(len(p)-s)*((4**s+(-2)**s)//2)-1)//3
        block_order=1 if not p else 1<<((max(p)-1).bit_length())
        out.append((c,z,block_order))
    return out

gu_mass=su_mass=Q(0)
dist=defaultdict(Q)
def visit(j,dim,det,invcent,fixed,roots,unip):
    global gu_mass,su_mass
    if dim==6:
        gu_mass+=invcent
        if det%N==0:
            # In PSU the semisimple order is the lcm of all root-ratio orders.
            order=lcm(unip,*(N//gcd(N,v-roots[0]) for v in roots))
            dist[order,fixed]+=3*invcent
            su_mass+=invcent
        return
    if j==len(orbits):
        return
    o=orbits[j]
    d=len(o)
    visit(j+1,dim,det,invcent,fixed,roots,unip)
    for n in range(1,(6-dim)//d+1):
        for c,z,u in local(d,n):
            visit(j+1,dim+d*n,det+n*sum(o),invcent/c,fixed+z,
                  roots+o,lcm(unip,u))
visit(0,0,0,Q(1),0,[],1)
U=9196830720
assert gu_mass==1 and su_mass==Q(1,3)
assert sum(dist.values())==sum(p*b for (o,b),p in dist.items())==1
assert all((p*U).denominator==1 for p in dist.values())
print("PSU6(2): (projective order, fixed singular lines, number of elements)")
print(sorted((o,b,int(p*U)) for (o,b),p in dist.items()))

# For h uniform in 2.U6(2), bound X=fix_Fi22(h).  Its mean is rank 3.
# Above an odd-order quotient element exactly one lift has odd order.
# On the 1408 pairs of noncommuting points that lift fixes both points
# of each invariant pair; its mate swaps them. A p-element fixes at
# least 1408 mod p pairs. Each tuple below is (mass,min X,max X);
# the admissible X values start at min X and increase by two.
def primepower(o):
    for p in (2,3,5,7,11,13,17,23):
        k=o
        while k%p==0:
            k//=p
        if k==1:
            return p
    return None

ranges=defaultdict(Q)
for (o,b),mass in dist.items():
    a=1+b
    if o==1:
        ranges[3510,3510]+=mass/2
        ranges[a,a]+=mass/2
    elif o%2:
        p=primepower(o)
        k=0 if p is None else 1408%p
        ranges[a,a]+=mass/2
        ranges[a+2*k,a+2816]+=mass/2
    else:
        ranges[a,a+2816]+=mass
assert sum(ranges.values())==1

L22=1-sum(p/Q(lo) for (lo,hi),p in ranges.items())
print("Fi22 degree 3510 certified lower bound",L22,"margin",L22-Q(89,325))

# Identity used at each stage: E_G[f(g)*A(f(g))]=E_H[A(f(h))].
# Therefore delta_next >= E_H[1/(1+X)] when X is the fixed count for
# the previous action restricted to its own point stabilizer.
# Minimize convex costs with a rational affine minorant and E_H[X]=3.
def envelope(k,lo,hi):
    s=Q(-1,k*(k+1))
    candidates={lo,hi}
    for v in range(k-3,k+3):
        if lo<=v<=hi and (v-lo)%2==0:
            candidates.add(v)
    return min(1/Q(1+v)-s*v for v in candidates)

L23,k23=max((3*Q(-1,k*(k+1))+
             sum(p*envelope(k,lo,hi) for (lo,hi),p in ranges.items()),k)
            for k in range(2,9))
print("Fi23 degree 31671 certified lower bound",L23,"k",k23,"margin",L23-Q(89,325))

# Another tower step: for f uniform on Fi22 put Y=fix_Fi23(h), h
# uniform in 2.Fi22 over that element. Y>=1+f, of that parity.
# First minorize 1/(1+Y); then pull its conditional bound back to
# 2.U6(2) using size bias. Large X are not truncated.
best=(Q(-1),None,None)
for k in range(2,7):
    s=Q(-1,k*(k+1))
    vals=[envelope(k,1+i,1+i+28160) for i in range(3511)]
    costs=[None]+[(vals[i]-vals[0])/i for i in range(1,3511)]
    # For any rational slope t the expression is an exact lower bound.
    slopes={Q(0)}
    for i in range(1,11):
        for j in range(i+1,15):
            slopes.add((costs[j]-costs[i])/(j-i))
    for t in slopes:
        # The lower endpoint in every range has the correct parity.
        # Precompute suffix minima; exact singleton ranges stay exact.
        adj=[None]+[costs[i]-t*i for i in range(1,3511)]
        suffix=adj[:]
        for i in range(3508,0,-1):
            suffix[i]=min(suffix[i],suffix[i+2])
        low=3*s+vals[0]+3*t+sum(
            p*(adj[lo] if lo==hi else suffix[lo]) for (lo,hi),p in ranges.items())
        if low>best[0]:
            best=(low,k,t)
print("Fi24'/Fi23 degree 306936 certified lower bound",best,
      "margin",best[0]-Q(89,325))
```
