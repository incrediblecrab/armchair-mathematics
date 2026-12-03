```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate, islice
from math import comb
from random import Random
from time import monotonic

# Evaluate the part-size recursion at all integer u first, so that each
# intermediate product needs only pointwise multiplication. Interpolate last.
M = 60
unit = tuple(range(1, M+2))
points = ((3,4), (7,8), (1,4), (1,8))
rng = Random(710194)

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
    n = max(len(a),len(d)+1)
    A = a+(0,)*(n+2-len(a))
    B = d+(0,)*(n+2-len(d))
    def walk(i,c,prev,left_end,right_end):
        if i==n:
            yield c
            return
        lo = A[i+1]
        hi = min(max(0,prev-1), B[i-1] if i else w-2)
        if left_end:
            hi = min(hi,A[i+1])
        if i and (right_end or prev>B[i-1]):
            lo = max(lo,B[i-1])
        for v in range(lo,hi+1):
            if not A[i+1]<v<A[i]:
                yield from walk(i+1,c+(v,) if v else c,v,
                                left_end or v==A[i+1],
                                right_end or (i>0 and v==B[i-1]))
    yield from walk(0,(),w-1,False,False)

class Budget(Exception):
    pass

deadline = float("inf")

@lru_cache(18000)
def prefix(w,a,b):
    # S_{w-1}(u+1)[a,b], at u=0,...,M.
    if monotonic()>deadline:
        raise Budget
    if w==1:
        assert not a and not b
        return unit
    A,B = bool(a and a[0]==w-1),bool(b and b[0]==w-1)
    if A and not B:
        return unit if a[1:]==b else None
    if A:
        h = prefix(w-1,a[1:],b[1:])
        return tuple(accumulate((0,)+tuple(-v for v in h[:-1]))) if h else None
    if not B:
        h = prefix(w-1,a,b)
        return tuple(accumulate(h)) if h else None
    row = [0]*(M+1)
    anyterm = False
    for j,c in enumerate(cuts(w,a,b[1:])):
        if j%128==0 and monotonic()>deadline:
            raise Budget
        U,V = prefix(w-1,a,c),prefix(w-1,c,b[1:])
        if U and V:
            anyterm = True
            for i,(p,q) in enumerate(zip(U[1:],V),1):
                row[i] -= p*q
    return tuple(accumulate(row)) if anyterm and any(row) else None

@lru_cache(None)
def kernel(d,p,q):
    # q^d*T[f](p/q) as a linear functional of f(0),...,f(d).
    return tuple((-1)**i * sum(comb(j,i)*(q-p)**j*q**(d-j)
                               for j in range(i,d+1)) for i in range(d+1))

def newton(row):
    h = []
    while row:
        h.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    while h and not h[-1]:
        h.pop()
    return tuple(h)

def bernstein(h):
    d=len(h)-1
    return tuple(sum((-1)**j*h[j]*comb(d-j,i) for j in range(d-i+1))
                 for i in range(d+1))

def evaluate(L,a,cap):
    w,d = L[0],sum(L)-sum(a)-1
    assert 0<=d<=M and L[1]==w-1 and (not a or a[0]<w-1)
    C = list(islice(cuts(w,a,L[2:]),cap+1))
    if len(C)>cap:
        raise Budget
    pairs = Counter()
    for c in C:
        U,V = prefix(w-1,a,c),prefix(w-1,c,L[2:])
        if U and V:
            pairs[U,V]+=1
    vals,ab,minus = [0]*(d+1),[0]*4,[0]*4
    W = [kernel(d,p,q)[1:] for p,q in points]
    for j,((U,V),mult) in enumerate(pairs.items()):
        if j%128==0 and monotonic()>deadline:
            raise Budget
        row = [-u*v for u,v in zip(U[1:d+1],V)]
        for i,v in enumerate(row,1):
            vals[i]+=v*mult
        for k,wt in enumerate(W):
            s = sum(x*y for x,y in zip(row,wt))
            ab[k]+=abs(s)*mult
            minus[k]+=(s<0)*mult
    h = newton(vals)
    assert h
    rec = []
    for (p,q),norm,nminus in zip(points,ab,minus):
        num=sum(v*(p-q)**j*q**(d-j) for j,v in enumerate(h))
        assert abs(num)<=norm
        rec.append((Q(num,norm) if norm else None, Q(num,q**d),
                    Q(norm,q**d),nminus,sum(pairs.values())))
    return rec,h

assert evaluate((3,2,1),(1,),5)[1]==(0,0,3,5,2)
leaders = (
    ((18,17,16,15,13,9,1),(13,11,10,4)),
    ((15,14,13,12,10,8,6,5,4,3,1),(10,8,7,6,5,2,1)),
    ((15,14,13,12,11,8,6,4,3,1),(11,9,7,6,2)),
)
assert evaluate(*leaders[0],2500)[0][3][0]==Q(525832457234169856,124448085207804791855537)
print("independent value-basis implementation reproduces previous leading ratio",flush=True)

def mutate(L,a):
    w=L[0]
    mode=rng.randrange(10)
    if mode<4:
        # Split part size k into two sizes; copy a new part into neither,
        # both, or just one boundary. This can grow the width nontrivially.
        k=rng.randint(1,w-2)
        new=rng.choice(((0,0),(1,1),(1,1),(0,0),(1,0),(0,1)))
        def expand(b,insert):
            return tuple(sorted([v+(v>=k) for v in b]+([k] if insert else []),
                                reverse=True))
        return expand(L,new[0]),expand(a,new[1])
    out=rng.randrange(2)
    b=set(L[2:] if out else a)
    if mode<8 and b:
        v=rng.choice(sorted(b))
        b.remove(v)
        t=v+rng.choice((-2,-1,1,2))
        if mode<7 and 1<=t<=w-2:
            b.add(t)
    else:
        b.add(rng.randint(1,w-2))
    t=tuple(sorted(b,reverse=True))
    return (L[:2]+t,a) if out else (L,t)

def seed():
    w=rng.randint(17,34)
    L=[w,w-1]
    while L[-1]>2:
        t=L[-1]-rng.choice((1,2,2,3,4,5))
        if t<1:
            break
        L.append(t)
    a=[]
    for v in L[1:]:
        t=min(a[-1]-1 if a else w-2,v-rng.choice((0,0,1,1,2,3)))
        if t<1:
            break
        a.append(t)
    return tuple(L),tuple(a)

def eligible(L,a):
    return (15<=L[0]<=38 and L[1]==L[0]-1 and a and a[0]<L[0]-1
            and len(L)>=len(a)+2 and 18<=sum(L)-sum(a)<=M+1 and connected(L,a))

beam=[[] for _ in points]
best=[None]*4
ratios=[[] for _ in points]
counts=Counter()
bsigns=Counter()
skipped=0
seen=set()
negative=None
start=monotonic()
for step in range(65000):
    if monotonic()-start>210 or sum(counts.values())>=1600:
        break
    j=step%4
    if step<len(leaders):
        L,a=leaders[step]
    elif step%13<3:
        L,a=seed()
    else:
        parent=rng.choice(beam[j])[1:] if beam[j] and step%11 else rng.choice(leaders)
        L,a=mutate(*parent)
        if step%5==0:
            L,a=mutate(L,a)
    if not eligible(L,a) or (L,a) in seen:
        continue
    seen.add((L,a))
    deadline=min(start+218,monotonic()+7)
    try:
        rec,h=evaluate(L,a,4200)
    except Budget:
        skipped+=1
        continue
    B=bernstein(h)
    bsigns["nonnegative" if min(B)>=0 else "mixed"]+=1
    counts[L[0]]+=1
    for k,(ratio,H,norm,nminus,ncuts) in enumerate(rec):
        if ratio is None:
            continue
        ratios[k].append(ratio)
        item=(ratio,L,a)
        beam[k].append(item)
        beam[k].sort()
        del beam[k][22:]
        if best[k] is None or item<best[k][0]:
            best[k]=(item,H,norm,nminus,ncuts,B)
        if H<0:
            negative=(L,a,points[k],H,h)
    if negative:
        break

print("completed by width",sorted(counts.items()),"budget/cut skips",skipped,
      "Bernstein signs",dict(bsigns))
for pt,v,rr in zip(points,best,ratios):
    if v:
        (r,L,a),H,norm,nminus,ncuts,B=v
        print("x",Q(*pt),"ratio",r,"L",L,"mu",a,"H",H,"abs",norm,
              "negative terms",nminus,"of",ncuts,
              "ratio<1/100000:",sum(t<Q(1,100000) for t in rr),
              "of",len(rr),"degree",len(B)-1,
              "B",[(i,b) for i,b in enumerate(B) if b])
print("negative full density",negative,flush=True)
```
