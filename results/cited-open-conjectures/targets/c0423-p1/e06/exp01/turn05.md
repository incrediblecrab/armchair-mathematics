```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from sympy import primerange

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def add(a,k,b):
    return tuple(x+k*y for x,y in zip(a,b))

def eg(a,b):
    if not b:
        return a,1,0
    g,r,s = eg(b,a%b)
    return g,s,r-a//b*s

planes = {}
for a in combinations_with_replacement(range(23),3):
    i,j,k = a
    if dot(a,a)>500 or gcd(*a)!=1:
        continue
    if any((i+s*j+t*k)%5==0 for s,t in product((-1,1),repeat=2)):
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
        if 2*abs(B)<=H:
            break
        v = add(v,-((2*B+H)//(2*H)),u)
    if dot(u,v)<0:
        v = tuple(-x for x in v)
    Q = (dot(u,u)//2,dot(u,v),dot(v,v)//2)
    planes.setdefault(Q,(a,u,v))

def disc(Q):
    a,b,c = Q
    return 4*a*c-b*b

@cache
def vals(Q,k):
    a,b,c = Q
    return {(a*x*x+b*x*y+c*y*y)%k for x in range(k) for y in range(k)}

def local_branch(Q,h):
    if 1 not in vals(Q,5):
        return False
    for q,units in ((3,{2}),(7,{1,2,4})):
        if not any((0<r and r%q==0 if h%q==0 else r%q in units)
                   for r in vals(Q,q*q)):
            return False
    return True

single = {3,4,20,35,40,51,67,72,75,88,99,100,115,120,123,132,163,
          180,187,195,228,235,267,280,315,340,408,420,435,483,520,532,
          660,708,760,840,1092,1320,1380,1428,1540,1848}
active = {h:{Q for Q in planes if local_branch(Q,h)} for h in (1,3,7,21)}
assert len(planes)==342 and len({disc(Q) for Q in planes})==265
print("h, locally compatible forms, discriminants, one-class-per-genus forms:",
      [(h,len(z),len({disc(Q) for Q in z}),sum(disc(Q) in single for Q in z))
       for h,z in active.items()])

def mark(Q,n0,n1,flags):
    a,b,c = Q
    d = disc(Q)
    lo,hi = 4*a*(10*n0+1),4*a*(10*n1+1)
    step = 20*a
    offsets = []
    for y in range(step):
        os = set()
        for x in range(10):
            if (a*x*x+b*x*y+c*y*y)%10==1:
                t = (2*a*x+b*y)%step
                os.update((t,(-t)%step))
        offsets.append(sorted(os))
    for y in range(isqrt(hi//d)+1):
        os = offsets[y%step]
        if not os:
            continue
        dy = d*y*y
        low = isqrt(lo-dy-1)+1 if dy<lo else 0
        high = isqrt(hi-dy)
        for t in os:
            for T in range(low+(t-low)%step,high+1,step):
                flags[(T*T+dy-4*a)//(40*a)-n0]=1

def explicit_P(n):
    t = 20*n+2
    for w in range(min(128,isqrt(t)//5)+1):
        z = t-25*w*w
        for u in range(1-isqrt(z)//10*10-10,isqrt(z)+1,10):
            s = z-u*u
            if s<0:
                continue
            v = isqrt(s)
            if v*v!=s:
                continue
            if v%5!=1:
                v = -v
            X,Y,Z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
            assert X*(5*X+1)+Y*(5*Y+1)//2+Z*(5*Z+1)//2==n
            return (u,v,w),(X,Y,Z)

for n0,n1,hs in [(2,100000,(1,3,7,21)),(1000001,1100000,(1,7)),
                 (100000001,100100000,(3,21))]:
    L = n1-n0+1
    simple,extra = bytearray(L),bytearray(L)
    for Q in set.union(*(active[h] for h in hs)):
        mark(Q,n0,n1,simple if disc(Q) in single else extra)
    sf = bytearray(b'\1')*L
    for q in primerange(3,isqrt(10*n1+1)+1):
        if q==5:
            continue
        q2 = q*q
        i = (-pow(10,-1,q2)-n0)%q2
        if i<L:
            sf[i::q2] = bytes(1+(L-1-i)//q2)
    counts,uncovered = defaultdict(Counter),{}
    for i in range(L):
        n = n0+i
        h = gcd(10*n+1,21)
        if not sf[i] or h not in hs or n%3==0 or n%7 not in (0,1,2,5):
            continue
        status = "singleton-genus" if simple[i] else "additional" if extra[i] else "off all planes"
        counts[h][status]+=1
        if status=="off all planes" and h not in uncovered:
            uncovered[h]=n
    print("window",n0,n1,dict((h,dict(z)) for h,z in sorted(counts.items())))
    print("least off-plane n per h; independent positive certificate (u,v,w),(X,Y,Z):",
          [(h,n,explicit_P(n)) for h,n in sorted(uncovered.items())])
```
