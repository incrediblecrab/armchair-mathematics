```python
from functools import cache
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from math import comb, prod
from hashlib import sha256
from time import monotonic

clock = monotonic()

@cache
def parts(n):
    if n == 0:
        return ((),)
    bit = 1 << (n-1)
    return tuple(new for p in parts(n-1) for new in
                 [p+(bit,)]+[p[:i]+(p[i]|bit,)+p[i+1:] for i in range(len(p))])

@cache
def bits(b):
    return tuple(i for i in range(b.bit_length()) if b >> i & 1)

def connected(A,b):
    v = b & -b
    while True:
        t = v
        for i in bits(v):
            t |= A[i] & b
        if t == v:
            return v == b
        v = t

@cache
def canon(A):
    if len(A) <= 1:
        return A
    cells = [tuple(range(len(A)))]
    while True:
        new = []
        for vs in cells:
            groups = defaultdict(list)
            for i in vs:
                groups[tuple(sum(A[i] >> j & 1 for j in c) for c in cells)].append(i)
            new.extend(tuple(g) for k,g in sorted(groups.items()))
        if len(new) == len(cells):
            break
        cells = new
    def orders(c):
        if all(not ((A[c[0]]^A[i]) & ~((1<<c[0])|(1<<i))) for i in c):
            return [c]
        return permutations(c)
    best = None
    for blocks in product(*(orders(c) for c in cells)):
        vs = sum(blocks,())
        code = tuple(sum((A[i]>>j&1)<<k for k,j in enumerate(vs)) for i in vs)
        if best is None or code < best:
            best = code
    return best

@cache
def quotients(A):
    n=len(A)
    out=Counter()
    valid={b for b in range(1,1<<n) if connected(A,b)}
    for p in parts(n):
        if not all(b in valid for b in p):
            continue
        if len(p)==n:
            out[A]+=1
            continue
        adj=[]
        for i,b in enumerate(p):
            nbr=0
            for u in bits(b):
                nbr |= A[u]
            adj.append(sum(1<<j for j,c in enumerate(p) if j!=i and c&nbr))
        out[canon(tuple(adj))]+=1
    return out

@cache
def reduced(comps):
    # A tree represents a free matroid on its edges.
    trees = sum(len(A)-1 for A in comps if sum(v.bit_count() for v in A)==2*(len(A)-1))
    other=[A for A in comps if sum(v.bit_count() for v in A)!=2*(len(A)-1)]
    return tuple(sorted(other+[(2,1)]*trees))

def add(D,p,d,v):
    for i,c in enumerate(p):
        z=v*c
        D[i]+=z
        D[i+d+1]-=z

def finish(D,r,dual=False):
    a=[]
    s=0
    for z in D[:r+1]:
        s+=z
        a.append(s)
    if dual:
        assert a.pop()==-(-1)**r
    return tuple(a)

@cache
def aug(comps):
    if not comps:
        return (1,)
    r=sum(len(A)-1 for A in comps)
    D=[0]*(r+2)
    for choices in product(*(quotients(A).items() for A in comps)):
        small=reduced(tuple(z[0] for z in choices))
        d=r-sum(len(A)-1 for A in small)
        if d:
            add(D,aug(small),d,(-1)**(d+1)*prod(z[1] for z in choices))
    return finish(D,r)

@cache
def S(n,k):
    if k<0 or n<k: return 0
    return 1 if n==0 else k*S(n-1,k)+S(n-1,k-1)

@cache
def crosses(n,s,plain=False):
    if plain and n==1: return (1,)
    r=n-int(plain)
    D=[0]*(r+2)
    for k in range(1,n+1):
        d=n-k+int(not plain)
        if not d: continue
        for i in range(s+1):
            v=sum(comb(s,a)*comb(s-a,b)*comb(b,i)*(-1)**(a+b-i)
                  *S(n-2*a-2*b,k-a-2*b)
                  for a in range(s+1) for b in range(i,s-a+1))
            if v: add(D,crosses(k,i,True),d,(-1)**(d+1)*v)
    return finish(D,r,True)

@cache
def local(h,t,both):
    # h hubs, t leaves; both means that the deleted leaf pair is present.
    n=h+t
    if n==1: return {((),1):1}
    out=Counter()
    for P in parts(n):
        col=[0]*n
        for j,b in enumerate(P):
            for i in bits(b): col[i]=j
        A=[0]*n
        for i,j in combinations(range(n),2):
            if j<h or (both and (i,j)==(h,h+1)): continue
            if (col[i]==col[j]) != (i<h): continue
            A[i] |= 1<<j
            A[j] |= 1<<i
        if connected(A,(1<<n)-1):
            out[reduced((canon(tuple(A)),)),len(P)]+=1
    return out

def reverse(N):
    n=N+2
    # W holds the sum over all untipped flats, with a formal weight for
    # each color partition: product of (q-1)_(c-1) over its blocks.
    W=Counter()
    for P in parts(n):
        d=len(P)
        singles=sum(b for b in P if b.bit_count()==1)
        s=int(singles&3==3)+int(singles&12==12)
        options=[]
        for b in P:
            h=(b&3).bit_count()
            options.append(local(h,b.bit_count()-h,b&12==12).items())
        for entry in product(*options):
            cs=reduced(sum((z[0][0] for z in entry),()))
            ex=tuple(sorted(z[0][1]-1 for z in entry if z[0][1]>1))
            W[d,s,cs,ex]+=prod(z[1] for z in entry)
    coeff=defaultdict(lambda:[0]*n)
    for (d,s,cs,ex),v in W.items():
        p=aug(cs)
        z=crosses(d,s)
        row=coeff[ex]
        for i,a in enumerate(p):
            for j,b in enumerate(z): row[i+j]+=v*a*b
    return coeff

def polynomial(rows,q):
    p=[0]*len(next(iter(rows.values())))
    for ex,row in rows.items():
        w=prod(prod(q-i for i in range(1,k+1)) for k in ex)
        for i,c in enumerate(row): p[i]+=w*c
    assert min(p)>0 and p==p[::-1]
    return p

def gamma(H):
    n=len(H)-1
    a=list(H)
    g=[]
    for i in range(n//2+1):
        v=a[i]
        g.append(v)
        for j in range(n-2*i+1): a[i+j]-=v*comb(n-2*i,j)
    assert not any(a)
    return g

def test(N):
    rows=reverse(N)
    # Exact expansions at q=2. Uniform alternating signs certify all q>=2.
    a=defaultdict(lambda:[0]*(N+2))
    for ex,row in rows.items():
        v=[1]
        for k in ex:
            for i in range(1,k+1):
                v=[u+(2-i)*w for u,w in zip([0]+v,v+[0])]
        for j,c in enumerate(v):
            for i,z in enumerate(row): a[j][i]+=c*z
    R=[gamma(row) for j,row in sorted(a.items()) if any(row)]
    deg=len(R[0])-1
    changes=0
    sign=1
    if all(p[0]>0 and p[-1]>0 for p in R):
        for e in range(-100,15):
            den=32<<max(-e,0)
            for i in range(32,64):
                num=-i<<max(e,0)
                if all(sign*sum(c*num**k*den**(deg-k) for k,c in enumerate(p))<0 for p in R):
                    sign=-sign
                    changes+=1
        changes+=sign!=(-1)**deg
    print("reverse nonzero gains: N",N,"degrees (q,gamma)",len(R)-1,deg,
          "uniform negative brackets q>=2",changes,"seconds",round(monotonic()-clock,2),flush=True)
    for q in (2,73,79):
        H=polynomial(rows,q)
        assert gamma(H)==[sum(row[i]*(q-2)**j for j,row in enumerate(R)) for i in range(deg+1)]
        print("q",q,"H(0)",H[0],"gamma",gamma(H),flush=True)

for N in (2,3,4,5,6,7):
    test(N)
```
