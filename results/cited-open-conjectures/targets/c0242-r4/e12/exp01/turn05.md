```python
from math import comb, isqrt
from collections import Counter
import numpy as np

# Intersect the surviving endpoint assignments with further necessary lattice
# congruences on the unknown middle. Retain a relation only if EVERY match in
# the corresponding join satisfies it. A relation is x_i = x_j XOR b; node n+1
# is the constant zero. This also records forced literals without branching.
class Relations:
    def __init__(self,n):
        self.z = n+1
        self.par = list(range(n+2))
        self.flip = [0]*(n+2)
        self.count = n+1
    def find(self,i):
        j = self.par[i]
        if i!=j:
            k,b = self.find(j)
            self.par[i] = k
            self.flip[i] ^= b
        return self.par[i],self.flip[i]
    def tie(self,i,j,b):
        x,u = self.find(i)
        y,v = self.find(j)
        if x==y:
            assert u^v==b
            return
        if x==self.z or (y!=self.z and x<y):
            x,y = y,x
        self.par[x] = y
        self.flip[x] = u^v^b
        self.count -= 1

def lucas(a,k,p):
    ans = 1
    while k:
        i,j = a%p,k%p
        if j>i:
            return 0
        ans = ans*comb(i,j)%p
        a //= p
        k //= p
    return ans

def digits(a,p):
    out = [0]
    h = 1
    while a:
        out = [i+j*h for j in range(a%p+1) for i in out]
        a //= p
        h *= p
    return out

def constraints(n):
    rows = []
    # The four shifted rows of order n-3 are an integral basis of tests over Q.
    # Work with them directly, including at primes where a change of basis is
    # singular modulo p.
    N = n-3
    for p in range(2,n+1):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        ii = digits(N,p)
        if len(ii)>240:
            continue
        # For a large digit, avoid computing an enormous binomial for every k.
        def small_lucas_row(x):
            vals = [1]
            for i in range(1,x+1):
                vals.append(vals[-1]*(x-i+1)*pow(i,-1,p)%p)
            return vals
        tables = []
        a = N
        while a:
            tables.append(small_lucas_row(a%p))
            a //= p
        w = {}
        for k in ii:
            a = k
            z = 1 if k%2==0 else -1
            for tab in tables:
                z = z*tab[a%p]%p
                a //= p
            w[k] = z
        S = sorted({i+j for i in ii for j in range(4)})
        data = [(i,tuple(w.get(i-j,0) for j in range(4))) for i in S]
        rows.append((p,data))
    return sorted(rows,key=lambda a:len(a[1]))

def pack(v,p):
    return sum(int(x%p)*p**j for j,x in enumerate(v))
def table(C,p,sgn):
    L = 1<<len(C)
    a = np.zeros(L,dtype=np.int64)
    for j in reversed(range(4)):
        t = np.empty(L,dtype=np.int64)
        t[0] = 0
        h = 1
        for c in C:
            t[h:2*h] = t[:h]+sgn*c[j]
            h *= 2
        a = a*p+(t%p)
    return a
def allmatches(C,t,p,cap):
    h = len(C)//2
    A = table(C[:h],p,1)
    order = np.argsort(A)
    A = A[order]
    # Include the target by translating each digit of the negative right keys.
    B = table(C[h:],p,-1)
    w = np.zeros(len(B),dtype=np.int64)
    for j in range(4):
        w += ((B//(p**j)%p+t[j])%p)*(p**j)
    lo = np.searchsorted(A,w)
    hit = np.flatnonzero(A[np.minimum(lo,len(A)-1)]==w)
    hi = np.searchsorted(A,w[hit],"right")
    total = int(np.sum(hi-lo[hit]))
    if total>cap:
        return total,None
    return total,[int(a)+(int(i)<<h) for i,e in zip(hit,hi) for a in order[lo[i]:e]]

def reduce_row(R,p,data,limit):
    const = [0]*4
    cols = {}
    for i,c in data:
        root,b = R.find(i)
        if b:
            for j in range(4):
                const[j] += c[j]
        if root!=R.z:
            a = cols.setdefault(root,[0]*4)
            for j in range(4):
                a[j] += (1-2*b)*c[j]
    C = [(r,tuple(x%p for x in c)) for r,c in cols.items() if any(x%p for x in c)]
    return C,tuple(-x%p for x in const)

def infer(R,C,words):
    # Equal binary columns up to negation in the matrix of all matching words.
    # Build signatures as bytes for efficient exact comparison.
    A = np.asarray(words,dtype=np.uint64)
    representative = {}
    for i,(r,c) in enumerate(C):
        b = int((words[0]>>i)&1)
        vals = ((A>>np.uint64(i))&np.uint64(1))^np.uint64(b)
        if not np.any(vals):
            R.tie(r,R.z,b)
        else:
            sig = np.packbits(vals.astype(np.uint8)).tobytes()
            if sig in representative:
                t,d = representative[sig]
                R.tie(r,t,b^d)
            else:
                representative[sig] = (r,b)

def edges(n,s,pattern):
    if pattern=="zero":
        return 0
    if pattern=="step":
        return 2*((4**s-1)//3)
    # Low-order nybble is 6 for even n, C for odd n.
    x = 6 if n%2==0 else 12
    return (x*((16**((s+1)//2)-1)//15)) if False else (
        (x*((16**((s+1)//2)-1)//15)) & ((1<<(2*s))-1))

def propagate(n,s,m,rows,limit=28):
    R = Relations(n)
    for d in range(s):
        for j,k in enumerate((d,n-d)):
            R.tie(k,R.z,(m>>(2*d+j))&1)
    old = R.count
    passes = []
    cache = {}
    for it in range(16):
        before = R.count
        wins = []
        for p,data in rows:
            C,t = reduce_row(R,p,data,limit)
            if len(C)>limit:
                continue
            desc = tuple(C),t
            if cache.get(p)==desc:
                continue
            cache[p] = desc
            total,words = allmatches([v for _,v in C],t,p,10000)
            if not total:
                print("inconsistent",n,s,"prime",p,"free in join",len(C),
                      "relations added",old-R.count,"passes",passes,flush=True)
                return
            if words is None:
                continue
            b = R.count
            infer(R,C,words)
            if b!=R.count:
                wins.append((p,len(C),total,b-R.count))
        passes.append((before-R.count,wins[:10]))
        if R.count==before:
            break
    fixed = [i for i in range(n+1) if R.find(i)[0]==R.z]
    fixedset = set(fixed)
    runs = []
    for i in fixed:
        if i-1 not in fixedset:
            j = i
            while j+1 in fixedset:
                j += 1
            runs.append((i,j))
    print("closure",n,"prefix depth",s,"new relations",old-R.count,
          "fixed bits",len(fixed),"unknown independent bits",R.count,
          "fixed intervals",runs[:26],"passes",passes,flush=True)
    if R.count==0:
        S = [k for k in range(n+1) if R.find(k)[1]]
        M = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
        print("complete profile",n,"support",S,"integer moments",M,flush=True)

# Control: a full reference comparison for the shifted-row MITM.
for p in (2,3,7,17,29):
    n = 30
    rows = dict(constraints(n))
    R = Relations(n)
    for i in range(n+1):
        if i%3!=1:
            R.tie(i,R.z,(i%7==0))
    C,t = reduce_row(R,p,rows[p],30)
    a,b = allmatches([v for _,v in C],t,p,10000)
    brute = [w for w in range(1<<len(C)) if
             all((sum(v[j] for i,(_,v) in enumerate(C) if w>>i&1)-t[j])%p==0
                 for j in range(4))]
    assert a==len(brute) and sorted(b)==brute
    print("conditional join control",p,len(C),a,flush=True)

for n in (8224,8225,8226,8227):
    s = n-8147+1
    rows = constraints(n)
    print("dimension",n,"retained sparse prime rows",len(rows),flush=True)
    for pat in (("zero","alternating") if n==8224 else ("zero","alternating","step")):
        print("starting endpoint pattern",pat,flush=True)
        propagate(n,s,edges(n,s,pat),rows)
```
