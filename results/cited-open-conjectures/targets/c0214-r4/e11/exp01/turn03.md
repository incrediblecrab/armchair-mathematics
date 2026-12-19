```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate, islice
from math import comb
from operator import mul, neg
from random import Random
from time import monotonic

# Accelerate the same part-size split: when a factor has at most one
# exposed diagonal cell, its shifted rows already form an ordinary skew
# diagram. For a connected ordinary skew diagram of height r and span b,
# the tip density is x^(b-1)(1-x)^(r-1).
#
# Indeed, in the flagged row-path determinant for tip <= u (entries 0..t-1),
# subtract the determinant for tip <= u-1. Only row 1 changes. At t=0
# rows i>=2 vanish on and above the diagonal; subdiagonal entries are 1
# by connectedness. The remaining entry, with its sign, is
# (-1)^(r-1) binom(u+b-1,b+r-2). Its discrete prefix at u+1 is below.

M = 84
pts = ((3,4),(7,8),(1,4),(1,8))
rng = Random(710195)

def connected(L,a):
    if len(a)>len(L):
        return False
    A = a+(0,)*(len(L)-len(a))
    ended = False
    for i,(l,v) in enumerate(zip(L,A)):
        if l<v or (l>v and (ended or (i and l<A[i-1]))):
            return False
        ended |= l==v
    return L[0]>A[0]

def cuts(w,a,d):
    n=max(len(a),len(d)+1)
    A=a+(0,)*(n+2-len(a))
    B=d+(0,)*(n+2-len(d))
    def walk(i,c,prev,left_end,right_end):
        if i==n:
            yield c
            return
        lo=A[i+1]
        hi=min(max(0,prev-1),B[i-1] if i else w-2)
        if left_end:
            hi=min(hi,A[i+1])
        if i and (right_end or prev>B[i-1]):
            lo=max(lo,B[i-1])
        for v in range(lo,hi+1):
            if not A[i+1]<v<A[i]:
                yield from walk(i+1,c+(v,) if v else c,v,
                                left_end or v==A[i+1],
                                right_end or (i>0 and v==B[i-1]))
    yield from walk(0,(),w-1,False,False)

class Budget(Exception):
    pass

ids={}
grids=[]
def intern(v):
    j=ids.get(v)
    if j is None:
        j=len(grids)
        ids[v]=j
        grids.append(v)
    return j

@lru_cache(None)
def mono(e,h):
    s=(-1)**h
    return intern(tuple(s*comb(u+e+1,e+h+1) for u in range(M+1)))

@lru_cache(12000)
def integrate(i,vertical):
    v=grids[i]
    return intern(tuple(accumulate((0,)+tuple(map(neg,v[:-1])) if vertical else v)))

deadline=float('inf')
@lru_cache(140000)
def prefix(w,a,b):
    if monotonic()>deadline:
        raise Budget
    L=(w,)+b
    if len(L)-len(a)<=1:
        r=len(L)
        while r>1 and len(a)>=r and L[r-1]==a[r-1]:
            r-=1
        e=w-(a[r-1] if len(a)>=r else 0)-r
        return mono(e,r-1)
    A=bool(a and a[0]==w-1)
    B=bool(b and b[0]==w-1)
    if A and not B:
        assert a[1:]==b
        return mono(0,0)
    if A:
        return integrate(prefix(w-1,a[1:],b[1:]),True)
    if not B:
        return integrate(prefix(w-1,a,b),False)
    pairs=Counter()
    for j,c in enumerate(cuts(w,a,b[1:])):
        if j%128==0 and monotonic()>deadline:
            raise Budget
        pairs[prefix(w-1,a,c),prefix(w-1,c,b[1:])]+=1
    assert pairs
    v=[0]*(M+1)
    for (i,j),k in pairs.items():
        U,V=grids[i],grids[j]
        for z,(u,s) in enumerate(zip(U[1:],V),1):
            v[z]-=k*u*s
    return intern(tuple(accumulate(v)))

@lru_cache(None)
def kernel(d,p,q):
    return tuple((-1)**i*sum(comb(j,i)*(q-p)**j*q**(d-j) for j in range(i,d+1))
                 for i in range(1,d+1))

@lru_cache(32000)
def products(i,j,d):
    row=tuple(-a*b for a,b in zip(grids[i][1:d+1],grids[j]))
    return row,tuple(sum(map(mul,row,kernel(d,p,q))) for p,q in pts)

def newton(v):
    h=[]
    while v:
        h.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    while h and not h[-1]:
        h.pop()
    return tuple(h)

def bern(h):
    d=len(h)-1
    return tuple(sum((-1)**j*h[j]*comb(d-j,i) for j in range(d-i+1))
                 for i in range(d+1))

def evaluate(L,a,cap):
    w,d=L[0],sum(L)-sum(a)-1
    assert d<=M and L[1]==w-1 and a[0]<w-1
    C=list(islice(cuts(w,a,L[2:]),cap+1))
    if len(C)>cap:
        raise Budget
    pairs=Counter()
    for k,c in enumerate(C):
        if k%128==0 and monotonic()>deadline:
            raise Budget
        pairs[prefix(w-1,a,c),prefix(w-1,c,L[2:])]+=1
    vals=[0]*(d+1)
    ab=[0]*4
    minus=[0]*4
    for k,((i,j),mult) in enumerate(pairs.items()):
        if k%128==0 and monotonic()>deadline:
            raise Budget
        row,v=products(i,j,d)
        for t,b in enumerate(row,1):
            vals[t]+=mult*b
        for t,b in enumerate(v):
            ab[t]+=mult*abs(b)
            minus[t]+=mult*(b<0)
    h=newton(vals)
    assert h
    rec=[]
    for k,(p,q) in enumerate(pts):
        num=sum(v*(p-q)**j*q**(d-j) for j,v in enumerate(h))
        assert abs(num)<=ab[k] and ab[k]>0
        rec.append((Q(num,ab[k]),Q(num,q**d),Q(ab[k],q**d),minus[k],len(C)))
    return rec,h

def parts(w):
    return [tuple(i+1 for i in reversed(range(w)) if mask>>i&1)
            for mask in range(1<<w)]

# Check the ordinary shortcut against the unshortened part recursion.
@lru_cache(None)
def literal(w,a,b):
    if w==1:
        return tuple(range(1,11))
    A=bool(a and a[0]==w-1)
    B=bool(b and b[0]==w-1)
    if A and not B:
        return tuple(range(1,11)) if a[1:]==b else (0,)*10
    if A:
        return tuple(accumulate((0,)+tuple(map(neg,literal(w-1,a[1:],b[1:])[:-1]))))
    if not B:
        return tuple(accumulate(literal(w-1,a,b)))
    row=[0]*10
    for c in parts(w-2):
        U,V=literal(w-1,a,c),literal(w-1,c,b[1:])
        for j,(u,v) in enumerate(zip(U[1:],V),1):
            row[j]-=u*v
    return tuple(accumulate(row))

checked=0
for w in range(1,7):
    for a in parts(w-1):
        for b in parts(w-1):
            L=(w,)+b
            if connected(L,a):
                assert literal(w,a,b)==grids[prefix(w,a,b)][:10],(L,a)
                checked+=1
print("part shortcut check:",checked,"connected cores",flush=True)

leaders=(
    ((21,20,19,18,16,11,2,1),(16,14,13,6,2)),
    ((21,20,19,18,16,12,6,3,2),(16,14,13,7,6,2)),
    ((18,17,16,15,13,9,1),(13,11,10,4)),
    ((15,14,13,12,10,8,6,5,4,3,1),(10,8,7,6,5,2,1)),
    ((15,14,13,12,11,8,6,4,3,1),(11,9,7,6,2)),
)
assert evaluate(*leaders[0],2500)[0][3][0]==Q(28617416154793054208,31769647746733803492021783)
print("width-21 density and cancellation benchmark reproduced",flush=True)

def mutate(L,a):
    w=L[0]
    mode=rng.randrange(12)
    if mode<5:
        k=rng.randint(1,w-2)
        t=rng.choice((1,1,1,2,3,4))
        ins=rng.choice(((0,0),(0,0),(1,1),(1,0),(0,1))) if t==1 else (0,0)
        def exp(b,i):
            return tuple(sorted([v+t*(v>=k) for v in b]+([k] if i else []),reverse=True))
        return exp(L,ins[0]),exp(a,ins[1])
    out=rng.randrange(2)
    b=set(L[2:] if out else a)
    if mode<10 and b:
        v=rng.choice(sorted(b))
        b.remove(v)
        k=v+rng.choice((-3,-2,-1,1,2,3))
        if mode<9 and 1<=k<=w-2:
            b.add(k)
    else:
        b.add(rng.randint(1,w-2))
    t=tuple(sorted(b,reverse=True))
    return (L[:2]+t,a) if out else (L,t)

def seed():
    w=rng.randint(17,44)
    r=rng.randint(4,min(11,w-2))
    L=(w,w-1)+tuple(sorted(rng.sample(range(1,w-1),r-2),reverse=True))
    n=r-rng.choice((2,2,3,3,4))
    a=[]
    for i in range(n):
        k=min(a[-1]-1 if a else w-2,L[i+1]-rng.choice((0,0,1,1,2,3)))
        if k<1:
            break
        a.append(k)
    return L,tuple(a)

def eligible(L,a):
    return (15<=L[0]<=65 and a and a[0]<L[0]-1 and 2<=len(L)-len(a)<=6
            and 22<=sum(L)-sum(a)<=M+1 and connected(L,a))

beam=[[] for _ in pts]
best=[None]*4
counts=Counter()
bsigns=Counter()
seen=set()
nr=nskip=0
negative=None
start=monotonic()
for step in range(60000):
    if monotonic()-start>208 or nr>=1600:
        break
    if len(grids)>11000:
        prefix.cache_clear()
        integrate.cache_clear()
        products.cache_clear()
        mono.cache_clear()
        ids.clear()
        grids.clear()
    k=step%4
    if step<len(leaders):
        L,a=leaders[step]
    elif step%11<2:
        L,a=seed()
    else:
        parent=rng.choice(beam[k])[1:] if beam[k] and step%9 else rng.choice(leaders)
        L,a=mutate(*parent)
        if step%5==1:
            L,a=mutate(L,a)
    if (L,a) in seen or not eligible(L,a):
        continue
    seen.add((L,a))
    deadline=min(start+218,monotonic()+6.0)
    try:
        rec,h=evaluate(L,a,7000)
    except Budget:
        nskip+=1
        continue
    B=bern(h)
    bsigns["mixed" if min(B)<0 else "nonnegative"]+=1
    counts[L[0]]+=1
    nr+=1
    for k,(r,H,A,n,c) in enumerate(rec):
        item=(r,L,a)
        beam[k].append(item)
        beam[k].sort()
        del beam[k][18:]
        if best[k] is None or item<best[k][0]:
            best[k]=(item,H,A,n,c,B)
        if H<0:
            negative=L,a,pts[k],H,h
    if negative:
        break
print("completed",nr,"by width",sorted(counts.items()),"skips",nskip,"Bernstein",bsigns)
for pt,v in zip(pts,best):
    if v:
        (ratio,L,a),H,A,n,c,B=v
        print("x",Q(*pt),"ratio",ratio,"lambda",L,"mu",a,"H",H,"abs",A,
              "negative terms",n,"of",c,"degree",len(B)-1,
              "B",[(i,b) for i,b in enumerate(B) if b])
print("negative full density",negative,flush=True)
```
