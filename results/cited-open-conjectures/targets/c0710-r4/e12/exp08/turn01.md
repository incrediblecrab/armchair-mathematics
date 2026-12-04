```python
from math import prod, isqrt, gcd
from itertools import combinations
from functools import lru_cache
from sympy import factorint

R = (0, 361, 576, 676, 729)
S = (0, 1, 3, 8, 46, 51, 53, 54)
P = sorted({int(p) for a,b in combinations(R,2) for p in factorint(b-a)})
G = [-1] + P
n = 4*len(G)
print("anchor and branch residues at 11:", sorted(i%11 for i in S), sorted(r%11 for r in R))
print("global squareclass generators:", G, "columns:", n)

def insert(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:
            B[k]=x
            return True
        x ^= B[k]
    return False

def reduce_by(B,x):
    for k in sorted(B,reverse=True):
        if (x>>k)&1:
            x ^= B[k]
    return x

T = [[prod(r-s for s in R if s!=r) if r==t else t-r for r in R] for t in R]
def glob(a):
    x= int(a<0)
    a=abs(a)
    for i,p in enumerate(P,1):
        while a%p==0:
            x ^= 1<<i
            a//=p
    assert a==1
    return x

TG = [sum(glob(a)<<(i*len(G)) for i,a in enumerate(row[:4])) for row in T]
tors={}
for t in TG:
    insert(tors,t)
assert len(tors)==4
constraints={}
complete=True
for p in [0]+P:
    w = 1 if not p else 3 if p==2 else 2
    target = 2 if not p else 6 if p==2 else 4

    @lru_cache(None)
    def loc(a):
        assert a
        if not p:
            return int(a<0)
        e=0
        while a%p==0:
            a//=p
            e^=1
        if p==2:
            u=a%8
            return e | (int(u in (3,7))<<1) | (int(u in (3,5))<<2)
        return e | (int(pow(a%p,(p-1)//2,p)!=1)<<1)

    B={}
    def pack(v):
        return sum(a<<(w*i) for i,a in enumerate(v[:4]))
    for row in T:
        insert(B,pack([loc(a) for a in row]))
    rt=len(B)

    def try_x(num,den):
        vals=[(num-den*r)*den for r in R]
        if 0 in vals:
            return
        v=[loc(a) for a in vals]
        if v[0]^v[1]^v[2]^v[3]^v[4]==0:
            insert(B,pack(v))

    if not p:
        for a,b in zip(R,R[1:]):
            try_x(a+b,2)
    else:
        for k in range(10):
            if len(B)==target:
                break
            for r in R:
                for j in range(1, max(p,32)):
                    if j%p:
                        try_x(r+p**k*j,1)
                        try_x(r-p**k*j,1)
        if p==2 and len(B)<target:
            for d in (4,16,64):
                for a in range(1,64,2):
                    try_x(a,d)
        if p>2 and len(B)<target:
            # Degree-two points over the unramified extension. The norm
            # of alpha-r is h(r), where h is alpha's minimal polynomial.
            for s in range(p):
                for t in range(1,p):
                    if pow((s*s-4*t)%p,(p-1)//2,p)!=p-1:
                        continue
                    v=[loc((r*r+s*r+t)%p) for r in R]
                    if v[0]^v[1]^v[2]^v[3]^v[4]==0:
                        insert(B,pack(v))
                if len(B)==target:
                    break
    assert len(B)<=target
    cols=[loc(g)<<(w*i) for i in range(4) for g in G]
    if len(B)==target:
        rem=[reduce_by(B,c) for c in cols]
        for j in range(4*w):
            insert(constraints,sum(((a>>j)&1)<<i for i,a in enumerate(rem)))
    else:
        complete=False   # Never impose membership in an underspanned image.
    print("place",p or "real","torsion/local/required",rt,len(B),target,
          "local pivots",sorted(B.values()),"cumulative constraints",len(constraints))

def kernel(B):
    K=[]
    for j in range(n):
        if j in B:
            continue
        x=1<<j
        for k in sorted(B):
            if (B[k]&x).bit_count()%2:
                x |= 1<<k
        K.append(x)
    return K

def decode(x):
    return [prod(g for j,g in enumerate(G) if (x>>(i*len(G)+j))&1) for i in range(4)]

assert all(not ((t&c).bit_count()%2) for t in TG for c in constraints.values())
extra=dict(tors)
print("all images complete:",complete,"rank upper bound:",n-len(constraints)-4)
for x in kernel(constraints):
    if insert(extra,x):
        print("extra class (first four coordinates):",decode(x))

# A rational point need not realize the anchors; this search is only for
# Mordell-Weil witnesses. A reduced finite U has square denominator.
Dmax=24
Nmax=30000
found=[]
indep=dict(tors)
for d in range(1,Dmax+1):
    den=d*d
    for a in range(1,Nmax+1):
        if gcd(a,d)!=1:
            continue
        v=[a-den*r for r in R]
        F=prod(v)
        if F<=0 or isqrt(F)**2!=F:
            continue
        cls=sum(glob(z//(isqrt(abs(z))**2) if isqrt(abs(z))**2==abs(z)
                     else int(prod(int(p) for p,e in factorint(abs(z)).items() if e%2))*(1 if z>0 else -1))
                <<(i*len(G)) for i,z in enumerate(v[:4]))
        found.append((a,d,isqrt(F),insert(indep,cls)))
print("nonbranch points (U=a/d^2, W=+sqrt(F)/d^5; new mod torsion):",found)
print("rank lower bound from these classes:",len(indep)-4)
```
