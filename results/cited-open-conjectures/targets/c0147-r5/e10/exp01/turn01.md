```python
from collections import Counter
from functools import cache
from math import comb, factorial, prod
import numpy as np

mu = (6, 4, 3, 1)
n = sum(mu)
cells = [(w-j, 1+sum(v >= j for v in mu[i+1:]))
         for i,w in enumerate(mu) for j in range(1,w+1)]
A, B = map(sum, zip(*cells))
assert (n,A,B) == (14,24,27)

def partitions(n, cap):
    if not n:
        yield ()
    else:
        for i in range(min(n,cap),0,-1):
            for p in partitions(n-i,i):
                yield (i,)+p

rho = list(partitions(n,n))
lam = [p for p in rho if all(sum(p[:i]) <= sum(mu[:i])
                             for i in range(1,len(p)+1))]
L = len(lam)
assert L == 83 and lam[0] == mu

@cache
def chi(p, cycles):
    if not cycles:
        return int(not p)
    m = len(p)
    beads = tuple(x+m-1-i for i,x in enumerate(p))
    ans = 0
    for i,b in enumerate(beads):
        c = b-cycles[0]
        if c < 0 or c in beads:
            continue
        moved = sorted(beads[:i]+beads[i+1:]+(c,), reverse=True)
        v = tuple(y-m+1+j for j,y in enumerate(moved))
        sign = (-1)**sum(c < y < b for y in beads)
        ans += sign*chi(tuple(x for x in v if x),cycles[1:])
    return ans

C = np.array([[chi(p,r) for p in lam] for r in rho], dtype=np.int64)
f = factorial(n)
z = [prod(i**m*factorial(m) for i,m in Counter(r).items()) for r in rho]
outer = C[:,:,None]*C[:,None,:]*np.array([f//x for x in z],dtype=np.int64)[:,None,None]
assert np.array_equal(outer.sum(axis=0), f*np.eye(L,dtype=np.int64))
assert np.abs(outer).sum(axis=0).max() <= f
outer = outer.reshape(len(rho),L*L)

# W[t,q,rho] is the coefficient of the scalar power-sum weight in (2.1).
W = np.empty((14,15,len(rho)),dtype=np.int64)
for j,r in enumerate(rho):
    q = np.zeros(15,dtype=np.int64)
    t = np.zeros(14,dtype=np.int64)
    q[0] = t[0] = 1
    for v in r:
        q[v:] -= q[:-v].copy()
        for b in range(v,14):
            t[b] += t[b-v]
    W[:,:,j] = t[:,None]*q[None,:]

# Split the numerator so that neither integer matrix multiplication overflows.
base = 1 << 17
hi,lo = np.divmod(W.reshape(-1,len(rho)),base)
limit = (1 << 63)-1
assert max(int(np.abs(hi).max()),base)*f < limit
H, R = hi @ outer, lo @ outer
Q, Hrem = np.divmod(H,f)
assert f*base+int(np.abs(R).max()) < limit
V = Hrem*base+R
assert not np.any(V % f)
M = (Q*base+V//f).reshape(14,15,L,L)
assert np.array_equal(M[0,0],np.eye(L,dtype=np.int64))
M[0,0] = 0
del W,hi,lo,H,R,Q,Hrem,V,outer

top = np.zeros((14,25),dtype=np.int64)
top[0,0] = 1
for a,b in cells:
    top[b:,a:] -= top[:14-b,:25-a].copy()

# Lexicographic (t,q) order also respects all dependencies of the recurrence.
X = np.zeros((14,25,L),dtype=np.int64)
rowbound = int(np.abs(M).sum(axis=(0,1,3)).max())
xbound = 0
for t in range(14):
    for q in range(25):
        m = min(15,q+1)
        g = M[:t+1,:m]
        v = X[:t+1,q-m+1:q+1][::-1,::-1]
        if rowbound*xbound <= limit:
            acc = np.einsum('thij,thj->i',g,v,optimize=False)
        else:
            acc = sum(g[b,a].astype(object) @ v[b,a].astype(object)
                      for b in range(t+1) for a in range(m))
        X[t,q,1:] = -acc[1:]
        X[t,q,0] = top[t,q]
        xbound = max(xbound,int(np.abs(X[t,q]).max()))
print("lower half: targets, nonzero entries, maximum absolute entry:",
      L,np.count_nonzero(X),xbound,flush=True)

N = np.concatenate((X,X[::-1,::-1]),axis=0)
nonzero = {}
print("small k: k, negative, zero, positive, min positive, identically zero targets")
for k in range(1,11):
    D = A+B*k-n
    sp = np.zeros((A+B*k+1,L),dtype=object)
    for j in range(B+1):
        sp[j*k:j*k+A+1] += N[j]
    for _ in range(n):
        sp = sp.cumsum(axis=0)
    assert not np.any(sp[D+1:])
    sp = sp[:D+1]
    assert np.array_equal(sp,sp[::-1])
    nonzero[k] = np.any(sp != 0,axis=0)
    if k == 1:
        assert np.flatnonzero(nonzero[k]).tolist() == [0]
    neg,zero,pos = (int(np.count_nonzero(v)) for v in (sp<0,sp==0,sp>0))
    print(k,neg,zero,pos,min(sp[sp>0]),int(sum(~nonzero[k])),flush=True)
    if neg:
        d,p = map(int,np.argwhere(sp<0)[0])
        print("candidate requiring independent check:",mu,lam[p],k,d,sp[d,p])

newton = np.array([[(-1)**(a-b)*comb(a,b) if b<=a else 0
                    for b in range(14)] for a in range(14)],dtype=object)
tri = np.add.outer(np.arange(14),np.arange(14)) <= 13
tri_indices = np.argwhere(tri)
U = 37+13*(37+1+37)
# For each band and each region: negative count, zero count, positive count,
# least positive. A negative Newton difference is NOT a negative coefficient.
stats = [[[0,0,0,None] for _ in range(3)] for h in range(14)]
first_negative = {}
cancellation = None
R0,S0 = np.arange(24)[:,None],np.arange(24)[None,:]
for p,shape in enumerate(lam):
    G = np.zeros((14,U+1),dtype=object)
    G[:,:25] = X[:,:,p]
    for _ in range(n):
        G = G.cumsum(axis=1)
    if shape == (6,4,1,1,1,1):
        assert [G[j,5-2*j] for j in range(3)] == [105,-122,17]

    def values(h,r,s):
        return sum(G[h-i,r+i*(r+1+s)] for i in range(h+1))

    for h in range(14):
        box = values(h,R0,S0)
        strip = values(h,R0,np.arange(24,38)[None,:]) @ newton.T
        corner = newton @ values(h,np.arange(24,38)[:,None],
                                 np.arange(14)[None,:]) @ newton.T
        for region,v in enumerate((box,strip,corner[tri])):
            st = stats[h][region]
            neg = int(np.count_nonzero(v<0))
            zero = int(np.count_nonzero(v==0))
            st[0] += neg
            st[1] += zero
            st[2] += v.size-neg-zero
            if v.size > neg+zero:
                mp = int(min(v[v>0]))
                st[3] = mp if st[3] is None else min(st[3],mp)
            if neg and (h,region) not in first_negative:
                ix = tuple(map(int,np.argwhere(v<0)[0]))
                loc = ix if region != 2 else tuple(map(int,tri_indices[ix[0]]))
                first_negative[h,region] = (shape,loc,int(v[ix]))
        if h >= 3:
            K = R0+1+S0
            mask = (box==0)&(K>=2)&(K<=10)&(2*(h*K+R0)<=10+27*K)
            for r,s in np.argwhere(mask):
                r,s = int(r),int(s)
                k,d = r+1+s,h*(r+1+s)+r
                if nonzero[k][p]:
                    terms = tuple(int(G[j,d-k*j]) for j in range(h+1))
                    mass = sum(x for x in terms if x>0)
                    if mass and (cancellation is None or mass>cancellation[0]):
                        cancellation = (mass,shape,k,d,terms)
print("bands: h; box, strip Newton, mixed Newton (negative,zero,positive,min positive)")
for h,st in enumerate(stats):
    print(h,*st)
print("first negative by band and region (0=coefficient; 1,2=differences):",first_negative)
print("largest sampled exact cancellation at zero in a nonzero small-k target:",cancellation)
```
