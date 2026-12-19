```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from sympy import factorint, primerange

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
    if gcd(*a)!=1 or dot(a,a)>500 or any(
        (i+s*j+t*k)%5==0 for s,t in product((-1,1),repeat=2)):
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
        H,B = dot(u,u),dot(u,v)
        if abs(2*B)<=H:
            break
        v = add(v,-((2*B+H)//(2*H)),u)
    if B<0:
        v = tuple(-x for x in v)
    Q = H//2,abs(B),dot(v,v)//2
    planes.setdefault(Q,(a,u,v))

def disc(Q):
    a,b,c = Q
    return 4*a*c-b*b

def chi(x,p):
    z = pow(x%p,(p-1)//2,p)
    return 0 if not z else (1 if z==1 else -1)

@cache
def oddparts(d):
    return tuple((q,k) for q,k in factorint(d).items() if q!=2)

def descriptor(Q):
    a,b,c = Q
    d = disc(Q)
    R = frozenset((a*x*x+b*x*y+c*y*y)%8 for x in range(8) for y in range(8))
    # For q^2|d there is no represented number of q-valuation one.
    return (frozenset(r for r in R if r%2),
            tuple((q,chi(e,q),chi(e*(d//q),q)) for q,k in oddparts(d)
                  for e in [a if a%q else c]))

groups = []
for d in sorted({disc(Q) for Q in planes}):
    buckets = defaultdict(list)
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a,a+1):
            c,r = divmod(d+b*b,4*a)
            if r or c<a or gcd(a,b,c)!=1 or (b<0 and (a==c or -b==a)):
                continue
            Q = a,b,c
            buckets[descriptor(Q)].append(Q)
    ambiguous = sum(b==0 or abs(b)==a or a==c for G in buckets.values() for a,b,c in G)
    assert len(buckets)==ambiguous and len({len(G) for G in buckets.values()})==1
    for (R,local),G in buckets.items():
        U = tuple(sorted({(a,abs(b),c) for a,b,c in G}))
        if all(Q in planes for Q in U):
            groups.append((d,len(G),U,R,local))
assert len(groups)==102 and sum(size==1 for d,size,U,R,L in groups)==42

@cache
def split(d,q):
    return chi(-d,q)==1

def test(group,m,fs):
    d,size,U,R,L = group
    return (m%8 in R and
            all((chi(m,q)==s if m%q else t!=0 and chi(m//q,q)==t)
                for q,s,t in L) and
            all(d%q==0 or split(d,q) for q in fs))

def squarefree_factors(start,step,count):
    rem = [start+step*i for i in range(count)]
    fs = [[] for _ in rem]
    for q in primerange(2,isqrt(rem[-1])+1):
        if step%q==0:
            assert start%q
            continue
        i0 = -start*pow(step,-1,q)%q
        for i in range(i0,count,q):
            while rem[i]%q==0:
                fs[i].append(q)
                rem[i]//=q
    for i,r in enumerate(rem):
        if r>1:
            fs[i].append(r)
    return [tuple(f) if len(f)==len(set(f)) else None for f in fs]

# Check the general squarefree criterion even outside m=1 mod 10:
# includes all 42 singleton genera, nonfundamental discriminants and
# conductor primes, not just the 18 singleton genera surviving the branches.
bound = 20001
small = squarefree_factors(1,2,(bound+1)//2)
comparisons = ramified = conductor = 0
for G in groups:
    d,size,U,R,L = G
    direct = bytearray(bound+1)
    for a,b,c in U:
        for y in range(isqrt(4*a*bound//d)+1):
            t = isqrt(4*a*bound-d*y*y)
            for x in range(-((t+b*y)//(2*a)),(t-b*y)//(2*a)+1):
                direct[a*x*x+b*x*y+c*y*y] = 1
    for i,f in enumerate(small):
        if f is None:
            continue
        m = 2*i+1
        assert test(G,m,f)==bool(direct[m]), (G,m,f,direct[m])
        comparisons += 1
        ramified += any(d%q==0 for q in f)
        conductor += any(d%(q*q)==0 for q in f)
print("Local vs exact global comparisons, sharing odd discriminant prime,",
      "sharing q with q^2|D|, disagreements:",comparisons,ramified,conductor,0)

def certificate(G,n):
    m = 10*n+1
    d,size,forms,R,L = G
    for Q in forms:
        a,b,c = Q
        normal,u,v = planes[Q]
        for y in range(isqrt(4*a*m//d)+1):
            t = 4*a*m-d*y*y
            s = isqrt(t)
            if s*s!=t:
                continue
            for z in (s,-s):
                x,r = divmod(z-b*y,2*a)
                if r:
                    continue
                V = tuple(x*i+y*j for i,j in zip(u,v))
                assert dot(V,V)==2*m and dot(V,normal)==0
                w, = [j//5 for j in V if j%5==0]
                uv = [j if j%5==1 else -j for j in V if j%5]
                if uv[0]%2==0:
                    uv.reverse()
                U,T = uv
                X,Y,Z = (U-1)//10,(T+5*w-1)//10,(T-5*w-1)//10
                assert X*(5*X+1)+Y*(5*Y+1)//2+Z*(5*Z+1)//2==n
                return Q,normal,(x,y),V,(X,Y,Z)
    raise AssertionError((d,n))

# Quantify the extra coverage from unions of planes that fill a genus,
# and exhibit a newly covered prime and a ramified composite case.
examples = {}
for n0,n1,branch in [(1000001,1100000,1),(100000001,100100000,2)]:
    fs = squarefree_factors(10*n0+1,10,n1-n0+1)
    counts = defaultdict(Counter)
    for i,f in enumerate(fs):
        n = n0+i
        if f is None or n%3!=branch or n%7 not in (0,1,2,5):
            continue
        m = 10*n+1
        h = gcd(21,m)
        matching = [G for G in groups if test(G,m,f)]
        status = ("single" if any(G[1]==1 for G in matching) else
                  "additional full genus" if matching else "neither")
        counts[h][status] += 1
        if status!="additional full genus":
            continue
        if h==1 and len(f)==1 and "prime -1912" not in examples:
            G, = matching
            assert G[0]==1912
            examples["prime -1912"] = (n,f,G)
        if h==7 and len(f)==2 and len(matching)==1 and matching[0][0]==203:
            examples.setdefault("7*p, unique full genus -203",(n,f,matching[0]))
        if len([q for q in f if 21%q])>=2:
            for G in matching:
                if any(G[0]%q==0 and 21%q for q in f):
                    examples.setdefault("ramified composite beyond baseline",(n,f,G))
    print("window",n0,n1,[(h,dict(z)) for h,z in sorted(counts.items())])
for label,(n,f,G) in examples.items():
    print(label,"n,factors(m),|D|,Q,normal,(x,y),V,(X,Y,Z):",
          n,f,G[0],*certificate(G,n))
```
