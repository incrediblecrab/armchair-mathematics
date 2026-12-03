```python
from itertools import product, combinations
from math import comb, lcm
from collections import Counter
from fractions import Fraction
import numpy as np

# Independent Tits control, without taking any class sizes or fusions as input.
# Use the 26-dimensional short-root ideal in the F4 adjoint module over F2.
def plus(a,b,k=1):
    return tuple(x+k*y for x,y in zip(a,b))
def neg(a):
    return tuple(-x for x in a)
short = set(product((-1,1), repeat=4))
long = set()
for i in range(4):
    for s in (-2,2):
        v = [0]*4
        v[i] = s
        short.add(tuple(v))
        for j in range(i):
            for t in (-2,2):
                v[j] = t
                long.add(tuple(v))
            v[j] = 0
R = short | long
S = sorted(short)
idx = {v:i for i,v in enumerate(S)}
assert (len(R),len(S)) == (48,24)
I = np.array([1<<i for i in range(26)],dtype=np.uint32)

# Coordinates of roots here are doubled. The final two basis vectors are
# the simple short coroots 2e4 and e1-e2-e3-e4, respectively.
h3,h4 = (0,0,0,2),(1,-1,-1,-1)
def root(a):
    A = I.copy()
    for i,b in enumerate(S):
        if b == neg(a):
            d = a[0]
            u = a[1]+d
            v = a[2]+d+u
            z = (a[3]+d+v)//2
            assert not (u%2 or v%2)
            A[i] ^= (1<<idx[a]) | ((z%2)<<24) | ((d%2)<<25)
        else:
            p = 0
            while plus(b,a,-p-1) in R:
                p += 1
            k = 1
            while plus(b,a,k) in R:
                c = plus(b,a,k)
                if comb(p+k,k)%2:
                    assert c in idx
                    A[i] ^= 1<<idx[c]
                k += 1
    for j,h in enumerate((h3,h4),24):
        dot = sum(x*y for x,y in zip(a,h))
        assert dot%2==0
        if dot//2%2:
            A[j] ^= 1<<idx[a]
    return A
def table(A):
    lookup = np.zeros((4,256),dtype=np.uint32)
    for k in range(4):
        for j in range(1,256):
            bit = j&-j
            i = 8*k+bit.bit_length()-1
            lookup[k,j] = lookup[k,j-bit] ^ (A[i] if i<26 else np.uint32(0))
    return lookup
def apply(t,x):
    return t[0,x&255]^t[1,(x>>8)&255]^t[2,(x>>16)&255]^t[3,x>>24]
def matprod(*aa):
    b = I
    for a in reversed(aa):
        b = apply(table(a),b)
    return b
r1,r2,r3,r4 = (0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)
rg = []
for sign in (1,-1):
    a,b,c,d = [tuple(sign*x for x in r) for r in (r1,r2,r3,r4)]
    # Diagram-fixed generators in the commuting pair and the B2 pair.
    rg.extend((matprod(root(a),root(d)),matprod(root(b),root(c),root(plus(b,c)))))
lookup = [table(A) for A in rg]
def orbit(seed):
    pts = [tuple(sorted(seed))]
    ix = {pts[0]:0}
    out = []
    for p in pts:
        x = np.asarray(p,dtype=np.uint32)
        row = []
        for t in lookup:
            y = tuple(sorted(map(int,apply(t,x))))
            if y not in ix:
                assert len(pts)<4000, "unexpected Ree orbit"
                ix[y]=len(pts)
                pts.append(y)
            row.append(ix[y])
        out.append(row)
    perms = np.asarray(out,dtype=np.uint16).T.copy()
    assert all(len(np.unique(g))==len(pts) for g in perms)
    return perms

v = 1<<idx[(2,0,0,0)]
w = int(apply(lookup[2],np.uint32(v)))
P = orbit((v,))
L = orbit((v,w,v^w))
assert (P.shape,L.shape)==((4,1755),(4,2925))
print("Explicit Ree octagon orbit degrees:",P.shape[1],L.shape[1],flush=True)

# Work only with commutators, hence inside the simple derived subgroup.
# Its known order is also checked below as an attained orbit-stabilizer bound.
N = 17971200
n = 2925
nh = N//n
rng = np.random.default_rng(20261205)
ip,il = (np.arange(k,dtype=np.uint16) for k in (1755,2925))
def prodpair(x,y):
    return x[0][y[0]],x[1][y[1]]
def invpair(x):
    return tuple(np.argsort(p).astype(np.uint16) for p in x)
def random_word():
    x = ip,il
    for j in rng.integers(4,size=36):
        x = prodpair((P[j],L[j]),x)
    return x
cg = []
for k in range(7):
    x,y = random_word(),random_word()
    cg.append(prodpair(invpair(prodpair(y,x)),prodpair(x,y)))
cp,cl = (np.asarray(z) for z in zip(*cg))

# Left transversal for the degree-2925 point stabilizer.
T = np.empty((n,len(ip)),dtype=np.uint16)
TL = np.empty((n,n),dtype=np.uint16)
T[0],TL[0] = ip,il
pts = [0]
seen = {0}
for x in pts:
    for s in range(len(cg)):
        y = int(cl[s,x])
        if y not in seen:
            seen.add(y)
            pts.append(y)
            T[y],TL[y] = cp[s,T[x]],cl[s,TL[x]]
assert len(pts)==n
def invrows(A):
    result = np.empty_like(A)
    result[np.arange(len(A))[:,None],A] = np.arange(A.shape[1],dtype=np.uint16)
    return result
TI,TLI = invrows(T),invrows(TL)
def schreier():
    i,s = int(rng.integers(n)),int(rng.integers(len(cg)))
    j = cl[s,i]
    return TI[j,cp[s,T[i]]],TLI[j,cl[s,TL[i]]]

# A tuple orbit of size 6144 certifies that these words give every h in H.
seed = rng.choice(1755,8,replace=False).astype(np.uint16)
hgen = []
for attempt in range(10):
    hgen.extend(schreier() for _ in range(3))
    hp,hl = (np.asarray(z) for z in zip(*hgen))
    assert np.all(hl[:,0]==0)
    parents,labels = [-1],[-1]
    a = seed[None,:]
    seen = {a.tobytes()}
    levels = []
    start = 0
    while len(seen)<nh:
        end = len(parents)
        nxt = []
        for s,g in enumerate(hp):
            b = g[a]
            take = []
            for i,row in enumerate(b):
                key = row.tobytes()
                if key not in seen:
                    seen.add(key)
                    parents.append(start+i)
                    labels.append(s)
                    take.append(i)
            if take:
                nxt.append(b[take])
        if not nxt:
            break
        levels.append((end,len(parents)))
        start = end
        a = np.concatenate(nxt)
        assert len(seen)<=nh
    if len(seen)==nh:
        break
else:
    raise ArithmeticError("failed to certify stabilizer")
print("Attained group order:",n,"*",len(seen),"=",n*len(seen),flush=True)
parents,labels = np.asarray(parents),np.asarray(labels)
H = np.empty((nh,len(ip)),dtype=np.uint16)
HL = np.empty((nh,n),dtype=np.uint16)
H[0],HL[0] = ip,il
for lo,hi in levels:
    for k in range(lo,hi,256):
        sl = slice(k,min(k+256,hi))
        H[sl] = hp[labels[sl,None],H[parents[sl]]]
        HL[sl] = hl[labels[sl,None],HL[parents[sl]]]
hist = Counter(map(int,np.count_nonzero(HL==il,axis=1)))
histD = N - n*sum(Fraction(m,f) for f,m in hist.items())
print("Degree-2925 stabilizer histogram:",sorted(hist.items()),"D:",histD,flush=True)

# Pack five degree-1755 images in 55 bits; prove they form a base in G=TH.
W = np.array([1<<(11*i) for i in range(5)],dtype=np.uint64)
def pack(x):
    return x.astype(np.uint64)@W
for _ in range(100):
    B = rng.choice(len(ip),5,replace=False)
    hb = np.unique(pack(H[:,B]))
    if len(hb)==nh and np.count_nonzero(np.isin(pack(TI[:,B]),hb))==1:
        break
else:
    raise ArithmeticError("base not certified")
hib = np.column_stack([np.argmax(H==b,axis=1) for b in B])
ih,it = np.arange(nh)[:,None],np.arange(n)[:,None]
def signature(g):
    visited = bytearray(len(g))
    cc = Counter()
    for i in range(len(g)):
        j = i
        k = 0
        while not visited[j]:
            visited[j]=1
            j=int(g[j])
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
def matches(s,x):
    j = np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[j]==x))
def power(g,k):
    r = np.arange(len(g),dtype=np.uint16)
    while k:
        if k&1:
            r = g[r]
        g = g[g]
        k >>= 1
    return r
orbs,rows = {},[]
covered = 0
def add(g,l):
    global covered
    sig = signature(g)
    ts = pack(TI[it,g[T[:,B]]])
    if any(matches(orb,ts) for orb in orbs.get(sig,())):
        return
    orb = np.unique(pack(H[ih,g[hib]]))
    assert nh%len(orb)==0
    c = (nh//len(orb))*matches(orb,ts)
    assert c and N%c==0
    orbs.setdefault(sig,[]).append(orb)
    o = lcm(*(k for k,m in sig))
    assert np.array_equal(power(l,o),il)
    rows.append((o,dict(sig).get(1,0),int(np.count_nonzero(l==il)),N//c))
    covered += N//c
    assert covered<=N
    for p in (2,3,5,13):
        if o%p==0:
            add(power(g,o//p),power(l,o//p))
add(ip,il)
for i in range(5000):
    if covered==N:
        break
    t,h = int(rng.integers(n)),int(rng.integers(nh))
    add(T[t,H[h]],TL[t,HL[h]])
assert covered==N
print("Tits classes (order,fix1755,fix2925,size):",sorted(rows))
print("Class sum:",covered)
for col,deg in [(1,1755),(2,2925)]:
    miss = sorted((r[0],r[3]) for r in rows if r[col]==0)
    assert sum(r[3]*r[col] for r in rows)==N
    D = sum(s for _,s in miss)
    print("degree",deg,"missed",miss,"D",D,"delta",Fraction(D,N),"margin",325*D-89*N)
    if deg==2925:
        assert D==histD==4921344 and 325*D==89*N
```
