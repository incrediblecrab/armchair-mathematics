```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from collections import defaultdict, Counter

# Look for additional sources whose complete point lists might be certified
# by a rank-zero elliptic quotient. Work with branch coordinate u=-x.
# A nonaffine split involution pairs indices by (s-h)(t-h)=m^2.
def sqrtq(q):
    if q < 0:
        return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

def split_models():
    for l in range(1,57):
        buckets=defaultdict(list)
        for s,t in combinations([i for i in range(1,57) if i!=l],2):
            if s+t==l:
                continue
            h=F(s*t,s+t-l)
            buckets[h].append((s,t))
        for h,pairs in buckets.items():
            if len(pairs)<2:
                continue
            m=sqrtq(h*(h-l))
            if not m:
                continue
            for p,r in combinations(pairs,2):
                S=tuple(sorted((0,l,*p,*r)))
                if len(set(S))!=6 or gcd(*S)!=1:
                    continue
                yield S,h,m,(0,p[0],r[0])

# With X=(u-h-m)/(u-h+m), paired roots become +/-b_i. The old
# infinities have X=1, ordinate +/-1 in the normalized symmetric model.
# Project to V=k X^2, W=k Y, with W^2=prod(V-k b_i^2).
def quotient(h,m,representatives):
    R=tuple(((s-h-m)/(s-h+m))**2 for s in representatives)
    k=1/prod(1-r for r in R)
    roots=tuple(sorted(k*r for r in R))
    assert prod(k-e for e in roots)==k*k
    return roots,(k,k)

def add(P,Q,roots):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        a,b,c=roots
        slope=((x-a)*(x-b)+(x-a)*(x-c)+(x-b)*(x-c))/(2*y)
    else:
        slope=(w-y)/(z-x)
    v=slope*slope+sum(roots)-x-z
    return v,slope*(x-v)-y

def torsion_order(P,roots):
    # Mazur: with full rational 2-torsion the only possible point orders
    # are 1,2,3,4,6,8. No non-torsion verdict needs a height cutoff.
    P2=add(P,P,roots)
    if P2 is None: return 2
    if P2==(P[0],-P[1]): return 3
    if P2[1]==0: return 4
    P3=add(P,P2,roots)
    if P3[1]==0: return 6
    P4=add(P2,P2,roots)
    if P4[1]==0: return 8
    return 0

def canon(roots):
    a,b,c=roots
    delta=b-a
    # Preserve the rational squareclass of the scaling, not just j.
    from sympy import factorint
    v=delta.numerator*delta.denominator
    d=prod(int(p) for p,e in factorint(v).items() if e%2)
    return F(d),d*(c-a)/delta

split_shapes=set()
nmodels=0
orders=Counter()
seed=defaultdict(list)
for S,h,m,reps in split_models():
    split_shapes.add(S); nmodels+=1
    for sign in (1,-1):
        roots,P=quotient(h,sign*m,reps)
        order=torsion_order(P,roots)
        orders[order]+=1
        if not order: continue
        key=canon(roots)
        seed[key].append((S,h,sign*m,reps,order))
print("primitive shapes",len(split_shapes),"paired models",nmodels,
      "quotient point orders (0=infinite)",dict(sorted(orders.items())))
print("distinct eligible elliptic curves",len(seed),
      "eligible source shapes",len({row[0] for rows in seed.values() for row in rows}))
for key,rows in sorted(seed.items(),key=lambda z:(-len(z[1]),z[0]))[:45]:
    S,h,m,reps,o=min(rows,key=lambda r:(r[0][-1],r[0],r[1],r[2]))
    print("elliptic roots (0,B,C)",*[str(v) for v in key],
          "models",len(rows),"source",S,"h,m",str(h),str(m),
          "representatives",reps,"order",o)
```
