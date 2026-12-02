```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from sympy import factorint

def dot(u,v):
    return sum(i*j for i,j in zip(u,v))

def add(u,t,v):
    return tuple(i+t*j for i,j in zip(u,v))

def eg(a,b):
    if not b:
        return a,1,0
    g,r,s = eg(b,a%b)
    return g,s,r-a//b*s

planes = {}
for a in combinations_with_replacement(range(23),3):
    i,j,k = a
    if gcd(*a)!=1 or dot(a,a)>500 or not all(
        (i+s*j+t*k)%5 for s,t in product((-1,1),repeat=2)):
        continue
    g,r,s = eg(j,k)
    u,v = (0,k//g,-j//g),(g,-i*r,-i*s)
    if sum(u)%2:
        if sum(v)%2:
            v = add(v,-1,u)
        u = add(u,1,u)
    elif sum(v)%2:
        v = add(v,1,v)
    while True:
        if dot(v,v)<dot(u,u):
            u,v = v,u
        A2,B = dot(u,u),dot(u,v)
        if abs(2*B)<=A2:
            break
        v = add(v,-((2*B+A2)//(2*A2)),u)
    if dot(u,v)<0:
        v = tuple(-x for x in v)
    Q = dot(u,u)//2,dot(u,v),dot(v,v)//2
    planes.setdefault(Q,(a,u,v))

def chi(x,p):
    z = pow(x%p,(p-1)//2,p)
    return 0 if not z else (1 if z==1 else -1)

def disc(Q):
    a,b,c = Q
    return 4*a*c-b*b

@cache
def oddparts(d):
    return tuple((q,k) for q,k in factorint(d).items() if q!=2)

@cache
def signature(Q):
    a,b,c = Q
    r8 = tuple(sorted({r for x in range(8) for y in range(8)
                       if (r:=(a*x*x+b*x*y+c*y*y)%8)%2}))
    return r8,tuple(chi(a if a%q else c,q) for q,k in oddparts(disc(Q)))

def unoriented(Q):
    a,b,c = Q
    return a,abs(b),c

# A plane realizes an unoriented class and thus BOTH proper classes
# [A,+B,C] and [A,-B,C]. Check whether the available planes together
# realize every proper class in a genus, not just for exponent-2 groups.
full = []
for d in sorted({disc(Q) for Q in planes}):
    groups = defaultdict(list)
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a,a+1):
            c,r = divmod(b*b+d,4*a)
            if r or c<a or gcd(a,b,c)!=1 or (b<0 and (-b==a or a==c)):
                continue
            Q = a,b,c
            groups[signature(Q)].append(Q)
    amb = sum(b==0 or abs(b)==a or a==c for G in groups.values() for a,b,c in G)
    assert len(groups)==amb and len({len(G) for G in groups.values()})==1
    for G in groups.values():
        if all(unoriented(Q) in planes for Q in G):
            full.append((d,len(G),tuple(sorted({unoriented(Q) for Q in G}))))
print("All-plane full genera by number of proper classes in genus:",
      sorted(Counter(size for d,size,G in full).items()))

def rules(h,r8):
    fixed = {5:chi(h,5)}
    if h%3:
        fixed[3] = -chi(h,3)
    if h%7:
        fixed[7] = chi(h,7)
    for d,size,G in full:
        Q = G[0]
        a,b,c = Q
        if h*r8%8 not in signature(Q)[0]:
            continue
        if any(chi(-d,q)!=1 for q in (3,7) if h%q==0 and d%q):
            continue
        req = {}
        for q,k in oddparts(d):
            e = a if a%q else c
            if h%q:
                want = chi(e*h,q)
            elif k==1:
                want = chi(e*(d//q)*(h//q),q)
            else:
                break
            if q in fixed and fixed[q]!=want:
                break
            if q not in fixed:
                req[q] = want
        else:
            yield d,size,G,tuple(sorted(q*s for q,s in req.items()))

# Each rule is a conjunction of Legendre signs; count union density
# exactly by independent fair CRT signs, not by sampling primes.
def minimize(terms):
    seen = []
    for t in sorted(set(terms),key=lambda t:(len(t),t)):
        if not any(z.issubset(t) for z in seen):
            seen.append(frozenset(t))
    return tuple(sorted(tuple(sorted(t)) for t in seen))

@cache
def union(terms):
    if not terms:
        return Fraction(0)
    if () in terms:
        return Fraction(1)
    occurs = Counter(abs(x) for t in terms for x in t)
    q = max(occurs,key=occurs.get)
    def branch(i):
        return minimize(tuple(y for y in t if y!=i) for t in terms if -i not in t)
    return (union(branch(q))+union(branch(-q)))/2

for h,expected in [(1,Fraction(59,64)),(3,Fraction(123,128)),
                   (7,Fraction(11,32)),(21,Fraction(25,32))]:
    base = total = Fraction(0)
    ids = set()
    for r8 in (1,3,5,7):
        R = list(rules(h,r8))
        ids.update((d,size,G) for d,size,G,t in R if size>1)
        p0 = union(minimize(t for d,size,G,t in R if size==1))
        p1 = union(minimize(t for d,size,G,t in R))
        print("h,r8,singleton and saturated prime fractions",h,r8,p0,p1)
        base += p0/4
        total += p1/4
    assert base==expected
    print("h, original, full-genus union, new, still uncovered:",h,base,total,total-base,1-total)
    print("additional branch-compatible full genera (|D|,size,unoriented classes):",
          sorted(ids))
    for d,size,G in sorted(ids)[:2]:
        print("plane identities for example genus",d,[(Q,planes[Q]) for Q in G])
```
