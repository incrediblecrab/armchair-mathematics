```python
from collections import Counter
from functools import cache
from itertools import accumulate, zip_longest
from math import factorial
from time import monotonic
import hashlib
import numpy as np

start = monotonic()
lam = (5,4,3,2,1)
first = (4,4,3,2,2)
n = sum(lam)

@cache
def parts(n, m):
    if not n:
        return ((),)
    return tuple((i,)+u for i in range(1,min(n,m)+1)
                 for u in parts(n-i,i))

P = [parts(i,i) for i in range(n+1)]
idx = [{s:j for j,s in enumerate(row)} for row in P]

@cache
def dom(v,u):
    return all(sum(v[:i]) >= sum(u[:i]) for i in range(1,len(u)+1))

@cache
def vert(u,r):
    return tuple(z for z in P[sum(u)+r] if all(
        b-a in (0,1) for a,b in zip_longest(u,z,fillvalue=0)))

@cache
def heights(u):
    return (0,)+tuple(sum(v>=j for v in u) for j in range(1,1+max(u,default=0)))+(0,)*(n+1)

def factors(pos,neg=()):
    c = Counter(pos)
    c.subtract(neg)
    return tuple(e if c[e]>0 else -e for e in sorted(c) for _ in range(abs(c[e])))

@cache
def hl(u,z):
    a,b = heights(u),heights(z)
    pos,neg = [],[]
    for j in range(1,z[0]+1):
        m,r = b[j]-b[j+1],b[j]-a[j]
        assert 0<=r<=m
        pos.extend(range(m-r+1,m+1))
        neg.extend(range(1,r+1))
    return factors(pos,neg)

@cache
def mac(u,z,k):
    a,b = heights(u),heights(z)
    pos,neg = [],[]
    for i,w in enumerate(u):
        if w != z[i]:
            continue
        for j in range(1,w+1):
            if a[j] != b[j]:
                arm,old,new = w-j,a[j]-1-i,b[j]-1-i
                pos.extend((k*arm+new+1,k*(arm+1)+old))
                neg.extend((k*(arm+1)+new,k*arm+old+1))
    return factors(pos,neg)

def hook(v,k):
    h = heights(v)
    return [k*(w-j)+h[j]-i for i,w in enumerate(v) for j in range(1,w+1)]

needed = set()
def gather(v):
    if v in needed:
        return
    needed.add(v)
    if v[0]==1:
        return
    e = tuple(w-1 for w in v if w>1)
    gather(e)
    for z in vert(e,len(v)):
        if z!=v:
            assert dom(v,z)
            gather(z)
gather(lam)
order = sorted(needed,key=lambda v:(sum(v),v))
targets = [first]+[u for u in P[n] if u!=first and dom(lam,u)]
target_ids = [idx[n][u] for u in targets]

def plan(k):
    ops = []
    for v in order:
        if v[0]==1:
            ops.append((v,None))
            continue
        e = tuple(w-1 for w in v if w>1)
        r = len(v)
        up = [(idx[sum(v)][z],idx[sum(e)][u],hl(u,z))
              for u in P[sum(e)] if dom(e,u) for z in vert(u,r)]
        down = [(z,mac(e,z,k)) for z in vert(e,r) if z!=v]
        assert not mac(e,v,k)
        ops.append((v,(e,up,down)))
    return ops

def modpow(x,d,p):
    y = 1
    while d:
        if d&1:
            y = y*x%p
        d >>= 1
        if d:
            x = x*x%p
    return y

def geom(x,N,p):
    z = [1]
    for _ in range(1,N):
        z.append(z[-1]*x%p)
    return np.array(z,dtype=np.int64)

def interp(V,p,g):
    N = V.shape[1]
    rev = [0]
    while len(rev)<N:
        rev = [2*i for i in rev]+[2*i+1 for i in rev]
    A = V[:,rev].copy(order='C')
    m = 2
    while m<=N:
        h = m//2
        B = A.reshape(len(A),-1,m)
        l = B[:,:,:h].copy()
        r = B[:,:,h:]*geom(pow(g,-((p-1)//m),p),h,p)%p
        B[:,:,:h] = (l+r)%p
        B[:,:,h:] = (l-r)%p
        m *= 2
    scale = geom(pow(g,-1,p),N,p)*pow(N,-1,p)%p
    return A*scale%p

def pieri_mod(k,N,p,ops):
    g = 3
    root = pow(g,(p-1)//N,p)
    assert pow(root,N//2,p)==p-1
    X = g*geom(root,N,p)%p
    V = np.empty((len(targets),N),dtype=np.int64)
    normkey = factors(hook(lam,k),[1]*n)
    for off in range(0,N,256):
        x = X[off:off+256]
        @cache
        def binom(e):
            a = (1-modpow(x,abs(e),p))%p
            if e<0:
                assert a.all()
                return modpow(a,p-2,p)
            return a
        @cache
        def weight(key):
            w = 1
            for e in key:
                w = w*binom(e)%p
            return w
        rows = {}
        for v,op in ops:
            if op is None:
                rows[v] = np.ones((1,len(x)),dtype=np.int64)
                continue
            e,up,down = op
            B = np.zeros((idx[sum(v)][v]+1,len(x)),dtype=np.int64)
            for i,j,key in up:
                B[i] += rows[e][j]*weight(key)%p
            for z,key in down:
                R = rows[z]
                B[:len(R)] -= R*weight(key)%p
            rows[v] = B%p
        C = rows[lam][target_ids]*weight(normkey)%p
        V[:,off:off+len(x)] = C*modpow((1-x)%p,n,p)%p
        weight.cache_clear()
        binom.cache_clear()
    return interp(V,p,g)

p1,p2 = 998244353,1004535809
bound = (1<<n)*factorial(n)
assert 2*bound < p1*p2

def recover(k):
    # Modified Macdonald q-degree <= n(lambda')=20; vertical degree <=140.
    deg = 20*k+140
    N = 1<<deg.bit_length()
    ops = plan(k)
    x,y = (pieri_mod(k,N,p,ops) for p in (p1,p2))
    t = ((y-x)%p2)*pow(p1,-1,p2)%p2
    a = x+p1*t
    a = np.where(a>p1*p2//2,a-p1*p2,a)
    assert not a[:,deg+1:].any()
    assert np.abs(a).max()<=bound
    return a[:,:deg+1].copy()

# The CRT bound also applies after a specialization that merges monomials:
# the Schur-positive modified Macdonald polynomial has dimension n! at (1,1).
# In undoing plethysm, s_rho[X-tX] has absolute Schur dimension <=2^n f^rho
# (split by the size of the second alphabet and use LR restriction/induction).
# Pairing against Q'_mu costs no more than dimension, since K_{rho,mu}(1)<=f^rho.
A141 = recover(141)
S = {u:[(*divmod(int(i),141),int(row[i])) for i in np.flatnonzero(row)]
     for u,row in zip(targets,A141)}
assert all(max(a for a,b,v in S[u])<=20 and
           max(b for a,b,v in S[u])<=35+sum(i*w for i,w in enumerate(u))
           for u in targets)
print("decoded",len(targets),"targets;",sum(map(len,S.values())),"nonzero entries;",
      "max abs",int(np.abs(A141).max()),"seconds",round(monotonic()-start,1),flush=True)

def specialize(s,k):
    f = [0]*(1+max(k*a+b for a,b,v in s))
    for a,b,v in s:
        f[k*a+b] += v
    return f

def quotient(f):
    for _ in range(n):
        f = list(accumulate(f))
    assert not any(f[-n:]), "nonzero remainder"
    f = f[:-n]
    while f and not f[-1]:
        f.pop()
    return f

def at(f,d):
    return f[d] if d<len(f) else 0

def support(f):
    return next(i for i,v in enumerate(f) if v), len(f)-1

for k,d,want in [(2,33,28342964),(3,43,164029598),(4,54,690415712)]:
    direct = recover(k)
    for u,row in zip(targets,direct):
        f = specialize(S[u],k)
        assert np.array_equal(row[:len(f)],f) and not row[len(f):].any()
    C = quotient(specialize(S[first],k))
    assert C[d]==want
    print("full-row cross-check",k,"priority support",support(C),"interior",C[d],flush=True)

def diffs(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

bad_newton = []
bad_actual = []
total_newton = total_finite = zeros_newton = neg_newton = 0
tails = 0
special = {k:[0,0,0] for k in (5,141)}
def inspect(c,where):
    global total_newton,zeros_newton,neg_newton
    total_newton += len(c)
    zeros_newton += c.count(0)
    neg_newton += sum(i<0 for i in c)
    if min(c)<0 and len(bad_newton)<8:
        bad_newton.append((where,c.index(min(c)),min(c)))

for u in targets:
    s = S[u]
    D = max(b for a,b,v in s)
    M = max(a for a,b,v in s)
    sample = []
    for k in range(1,D+16):
        f = quotient(specialize(s,k))
        if min(f)<0:
            bad_actual.append((u,k,f.index(min(f)),min(f)))
        if k<=D:
            total_finite += 1
        else:
            sample.append(f)
    for k,stats in special.items():
        f = quotient(specialize(s,k))
        if min(f)<0:
            bad_actual.append((u,k,f.index(min(f)),min(f)))
        lo,hi = support(f)
        stats[0] += sum(v>0 for v in f)
        stats[1] += (f[lo]==f[hi]==1 and all(v>0 for v in f[lo:]))
        stats[2] = max(stats[2],hi)
        if u==first:
            d = (lo+hi)//2
            print("priority",k,"D,M",D,M,"support",(lo,hi),"midpoint",d,f[d],
                  "numerator min",min(v for a,b,v in s),flush=True)
    for j in range(M+1):
        for r in range(D):
            c = diffs([at(f,j*(D+1+i)+r) for i,f in enumerate(sample)])
            inspect(c,(u,j,"fixed s",r))
        # x=s-D, y=k-s-1. Total degree <=14, so the simplex suffices.
        col = [diffs([at(sample[x+y],j*(D+1+x+y)+D+x)
                      for y in range(n-x)]) for x in range(n)]
        for v in range(n):
            c = diffs([col[x][v] for x in range(n-v)])
            inspect(c,(u,j,"bulk y order",v))
            if j==M:
                assert not any(c), "tail polynomial nonzero"
        if j==M:
            tails += 1

print("finite quotients k=1..D",total_finite,"Newton entries",total_newton,
      "zero",zeros_newton,"negative",neg_newton,"zero tails",tails)
print("k: [positive coefficient count, gapless unit-endpoint targets, max degree]",special)
print("first negative Newton entries (not counterexamples)",bad_newton)
if bad_actual:
    u,k,d,v = bad_actual[0]
    row = recover(k)[targets.index(u)]
    check = quotient(list(map(int,row)))[d]
    assert check==v<0
    print("DIRECT PIERI VERIFIED",lam,u,k,d,v)
else:
    print("no negative integer samples")
print("seconds",round(monotonic()-start,1))
```
