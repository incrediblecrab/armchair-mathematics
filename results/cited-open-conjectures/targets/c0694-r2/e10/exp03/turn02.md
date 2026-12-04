```python
from itertools import combinations
from math import factorial, gcd
from collections import Counter
import numpy as np

# Project both the transposition equations and the one-mark-per-H-coset
# equations onto output partitions into four unordered tetrads.
X = tuple(range(16))
U = factorial(4)**5
rhs = U//2
Kord = 2688
def closure(gens):
    G = [X]
    seen = {X}
    for a in G:
        for b in gens:
            c = tuple(b[i] for i in a)
            if c not in seen:
                seen.add(c)
                G.append(c)
    return G

def sw(i,j):
    return tuple(j if x==i else i if x==j else x for x in X)

K = closure([tuple(x^1 for x in X)] + [
    tuple(x ^ (((x>>j)&1)<<i) for x in X)
    for i in range(4) for j in range(1,4) if i!=j])
assert len(K)==Kord and all({k[0],k[1]}=={0,1} for k in K)
T = [sw(i,j) for i,j in combinations(X,2)]
# H = disjoint union hK; index hK by the preimage of {0,1}.
HR = []
for a,b in combinations(X,2):
    basis = [a^b]
    span = {0,a^b}
    for v in (1,2,4,8):
        if v not in span:
            basis.append(v)
            span |= {w^v for w in span}
    assert len(basis)==4
    h = [0]*16
    for x in X:
        y = a
        for j,v in enumerate(basis):
            if (x>>j)&1: y ^= v
        h[y] = x
    assert {h[a],h[b]}=={0,1}
    HR.append(tuple(h))

four = np.array(list(combinations(X,4)),dtype=np.int16)
masks = (1<<four.astype(np.int32)).sum(1).astype(np.int32)
rank = np.full(65536,-1,dtype=np.int16)
rank[masks] = np.arange(len(four),dtype=np.int16)
n4 = len(four)
sp = np.full((n4,n4),-1,dtype=np.int8)
un = np.full(65536,-1,dtype=np.int32)
for block in combinations(X,8):
    m = sum(1<<j for j in block)
    if 0 in block: un[m] = 0
    for j,c in enumerate(combinations(block[1:],3)):
        u = (1<<block[0]) + sum(1<<i for i in c)
        s,t = int(rank[u]),int(rank[m^u])
        assert s<t
        sp[s,t] = j
un[un==0] = np.arange(6435,dtype=np.int32)

def maps(perms):
    out = []
    for i in range(0,len(perms),64):
        g = np.asarray(perms[i:i+64],dtype=np.int16)
        m = (1<<g[:,four].astype(np.int32)).sum(2)
        out.append(rank[m])
    return np.concatenate(out)
km,tm,hm = map(maps,(K,T,HR))
def keys(sortedrows):
    a,b,c,d = sortedrows.T
    return ((un[masks[a]|masks[b]]*35+sp[a,b])*35+sp[c,d])
def act(v,arr):
    return np.sort(arr[:,v],axis=1)
orbit = np.full(6435*35*35,-1,dtype=np.int32)
roots, sizes = [], []
def discover(v):
    i = len(roots)
    z = np.unique(keys(act(v,km)))
    assert np.all(orbit[z]==-1) and Kord%len(z)==0
    orbit[z] = i
    roots.append(v.copy())
    sizes.append(len(z))
start = np.sort(rank[np.array([15,240,3840,61440])])
discover(start)
neigh = []
for v in roots:
    w = act(v,tm)
    z = keys(w)
    for j in np.flatnonzero(orbit[z]<0):
        if orbit[z[j]]<0:
            discover(w[j])
    neigh.append(orbit[z])
n = len(roots)
assert sum(sizes)==factorial(16)//U
D = Kord//np.array(sizes,dtype=np.int64)
A = np.array([np.bincount(r,minlength=n) for r in neigh],dtype=np.int64)
assert np.all(A.sum(1)==120)
assert np.array_equal(np.array(sizes)[:,None]*A,(np.array(sizes)[:,None]*A).T)
# f_i=|E intersect Ue| on each K-orbit of partitions; f_i=D_i*x_i
# with x_i integral. Each H-orbit gives sum_{hK} f(Ueh)=|U|/2.
done = set()
B = []
for i,v in enumerate(roots):
    if i in done: continue
    ids = orbit[keys(act(v,hm))]
    assert min(ids)>=0 and i in ids and done.isdisjoint(map(int,ids))
    done.update(map(int,ids))
    B.append(np.bincount(ids,minlength=n))
assert len(done)==n
B = np.array(B,dtype=np.int64)
print("partition count, K-orbits, H-orbits:",sum(sizes),n,len(B),flush=True)
print("K stabilizer orders and multiplicities:",sorted(Counter(D.tolist()).items()),flush=True)
M = np.vstack([A,B])*D
r = np.full(len(M),rhs,dtype=np.int64)
div = np.gcd.reduce(M,axis=1)
print("row divisor failures:",np.flatnonzero(r%div).tolist(),flush=True)
# Cancel all row contents allowed by the RHS before modular elimination.
div = np.gcd(div,r)
M //= div[:,None]
r //= div
def modtest(M,r,p):
    a = (np.column_stack((M,r))%p).astype(np.int16)
    h = 0
    for j in range(M.shape[1]):
        k = np.flatnonzero(a[h:,j])
        if not len(k): continue
        k = h+int(k[0])
        if k!=h: a[[h,k]] = a[[k,h]]
        a[h,j:] = (a[h,j:]*pow(int(a[h,j]),-1,p))%p
        i = np.flatnonzero(a[h+1:,j])+h+1
        for chunk in range(0,len(i),96):
            s = i[chunk:chunk+96]
            a[s,j:] = (a[s,j:] - a[s,j,None]*a[h,j:])%p
        h += 1
        if h==len(a): break
    bad = np.count_nonzero(a[h:,-1])
    return (h,h+int(bool(bad)),int(bad))
for p in (5,2,3,7):
    print("prime",p,"(coefficient rank, augmented rank, contradictory residuals)",
          modtest(M,r,p),flush=True)
```
