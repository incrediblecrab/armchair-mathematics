```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import prod, isqrt

# Extract a short, independently checkable certificate for the span-56
# mask U. This checks the same hypothesis, not a second exclusion method.
M = (0,3,5,10,14,17,28,33,39,48,54,55,56)
S = (33,39,48,54,55,56)
p = 59
sq = {i*i % p for i in range(1,p)}
def witnesses(B):
    return tuple(tuple(t for t in range(p) if all(
        ((t+i)%p==0 or (((t+i)%p in sq)==(e==1))) for i in B))
        for e in (1,-1))
for k in range(1,len(M)+1):
    small = next((b for b in combinations(M,k) if witnesses(b)==((),())), None)
    if small is not None: break
B = next(b for k in range(len(S),len(M)+1) for b in combinations(M,k)
         if set(S)<=set(b) and witnesses(b)==((),()))
print("minimal forcing subset of U:",small,"smallest containing S:",B)
print("prefix witness counts for B (+,-):",
      [tuple(map(len,witnesses(B[:j]))) for j in range(1,len(B)+1)])

# Odd-degree chart: X=-420/(x+54), Y=58800*y/(x+54)^3.
r=(-20,-28,-70,420,210)
y=58800
G=(-1,2,3,5,7,11,17,23)
assert prod(-i for i in r)==y*y
def supported(d):
    d=abs(d)
    for l in G[1:]:
        while d%l==0: d//=l
    return d==1
assert all(supported(a-b) for a,b in combinations(r,2))
tors=[tuple(a-b if a!=b else prod(a-z for z in r if a!=z) for b in r) for a in r]
def loc(x,l):
    if l==-1: return int(x<0)
    v=0
    while x%l==0: v^=1; x//=l
    if l==2: return v | ((x%4//2)<<1) | (int(x%8 in (3,5))<<2)
    return v | (int(pow(x%l,(l-1)//2,l)==l-1)<<1)
def dual(x,l):
    if l==-1: return x
    if l==2: return ((x>>2)&1) | (x&2) | ((x&1)<<2)
    return ((x>>1)^((x&1)*int(l%4==3))) | ((x&1)<<1)
def insert(A,x):
    for k in sorted(A,reverse=True):
        if x>>k&1: x^=A[k]
    if x: A[x.bit_length()-1]=x; return True
    return False

# Identify the generating LOCAL points explicitly. W_i denotes the i-th
# Weierstrass point in the displayed order of roots; an integer is an
# abscissa at which the product is a local square.
H={}
for l in G:
    w=1 if l==-1 else 3 if l==2 else 2
    pts=[("W"+str(i),v) for i,v in enumerate(tors)]
    xs=[0]+[z for a in range(1,1000) for z in (a,-a)]
    pts.extend((z,tuple(z-b for b in r)) for z in xs if z not in r)
    A={}; used=[]
    for name,v in pts:
        row=tuple(loc(z,l) for z in v)
        if reduce(xor,row) or not insert(A,sum(t<<(w*j) for j,t in enumerate(row))):
            continue
        used.append(name)
        h=tuple(dual(a,l) for a in row)
        eq=sum(((((h[j]^h[4])&loc(g,l)).bit_count()&1)<<(len(G)*j+i))
               for j in range(4) for i,g in enumerate(G))
        insert(H,eq)
        if len(A)==2*w: break
    print("place",l,"local generators",used,"cumulative global equation rank",len(H))
assert len(H)==27
print("global ambient dimension",4*len(G),"kernel",4*len(G)-len(H),
      "rational 2-torsion dimension",4,"rank upper bound",4*len(G)-len(H)-4)

# Independently recover the logarithm from root velocities in F_(p^2),
# using the two Mumford pairs printed in turn 4. This does not use
# polynomial quotient-ring inversion or its coefficient-of-X formula.
u,v=(3474,1897,1),(782,1122)
U,V=(819,1720,1),(1785,2420)
assert all((a-b)%p==0 for a,b in zip(u+v,U+V))
ns=next(z for z in range(2,p) if z not in sq)
def add(a,b): return ((a[0]+b[0])%p,(a[1]+b[1])%p)
def mul(a,b): return ((a[0]*b[0]+ns*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def scale(a,k): return (a[0]*k%p,a[1]*k%p)
def div(a,b):
    norm=(b[0]**2-ns*b[1]**2)%p
    return scale(mul(a,(b[0],-b[1])),pow(norm,-1,p))
def val(a,h):
    t=(0,0)
    for c in reversed(a): t=add(mul(t,h),(c,0))
    return t
F=[(a,b) for a in range(p) for b in range(p)]
roots=[h for h in F if val(u,h)==(0,0)]
assert len(roots)==2
du=tuple((a-b)//p for a,b in zip(U,u))
L0=L1=(0,0)
for h in roots:
    dh=div(scale(val(du,h),-1),val((u[1],2),h))
    dy=div(dh,scale(val(v,h),2))
    L0=add(L0,dy); L1=add(L1,mul(h,dy))
print("shifted divisor abscissae over F_59[sqrt(%d)]"%ns,roots,
      "log(3296 D)/59 mod 59",(L0,L1))
assert (L0,L1)==((0,0),(31,0))
print("2Y at the two infinity images mod 59:",2*y%p,-2*y%p)
print("benchmark counts for N=52,...,58:",
      [sum(isqrt(1+24*i)**2==1+24*i for i in range(n)) for n in range(52,59)])
```
