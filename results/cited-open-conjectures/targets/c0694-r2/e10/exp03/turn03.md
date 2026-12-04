```python
from itertools import combinations
from collections import Counter
from math import factorial
import numpy as np

# Test the previous projection over powers of 5. Rank modulo 5 alone
# need not detect a contradiction in the integral marking equations.
X = tuple(range(16))
U = 24**5
gens = [tuple(x ^ 1 for x in X)] + [
    tuple(x ^ (((x >> j) & 1) << i) for x in X)
    for i in range(4) for j in (1, 2, 3) if i != j]
K = [X]
seen = {X}
for a in K:
    for b in gens:
        c = tuple(b[i] for i in a)
        if c not in seen:
            K.append(c)
            seen.add(c)
assert len(K) == 2688
T, HR = [], []
for a,b in combinations(X,2):
    T.append(tuple(b if x==a else a if x==b else x for x in X))
    basis = [a^b]
    span = {0,a^b}
    for v in (1,2,4,8):
        if v not in span:
            basis.append(v)
            span |= {w^v for w in span}
    h = [0]*16
    for x in X:
        y = a
        for j,v in enumerate(basis):
            if x & (1<<j):
                y ^= v
        h[y] = x
    HR.append(tuple(h))

four = np.array(list(combinations(X,4)),dtype=np.int16)
masks = (1<<four.astype(np.int32)).sum(1).astype(np.int32)
rank = np.full(65536,-1,dtype=np.int16)
rank[masks] = np.arange(len(four))
sp = np.full((len(four),len(four)),-1,dtype=np.int8)
un = np.full(65536,-1,dtype=np.int32)
for block in combinations(X,8):
    m = sum(1<<j for j in block)
    if 0 in block:
        un[m] = 0
    for j,c in enumerate(combinations(block[1:],3)):
        u = (1<<block[0]) + sum(1<<i for i in c)
        s,t = rank[u],rank[m^u]
        sp[s,t] = j
un[un==0] = np.arange(6435)
def maps(P):
    out = []
    for i in range(0,len(P),64):
        g = np.array(P[i:i+64],dtype=np.int16)
        out.append(rank[(1<<g[:,four].astype(np.int32)).sum(2)])
    return np.concatenate(out)
km,tm,hm = map(maps,(K,T,HR))
def keys(w):
    a,b,c,d = w.T
    return (un[masks[a]|masks[b]]*35+sp[a,b])*35+sp[c,d]
def act(v,m):
    return np.sort(m[:,v],axis=1)
orbit = np.full(6435*35*35,-1,dtype=np.int32)
roots,sizes = [],[]
def discover(v):
    z = np.unique(keys(act(v,km)))
    assert np.all(orbit[z]<0)
    orbit[z] = len(roots)
    roots.append(v.copy())
    sizes.append(len(z))
discover(np.sort(rank[[15,240,3840,61440]]))
rows = []
for v in roots:
    w = act(v,tm)
    z = keys(w)
    for j in np.flatnonzero(orbit[z]<0):
        if orbit[z[j]]<0:
            discover(w[j])
    rows.append(orbit[z])
n = len(roots)
A = np.array([np.bincount(r,minlength=n) for r in rows],dtype=np.int32)
done,B = set(),[]
for i,v in enumerate(roots):
    if i not in done:
        r = orbit[keys(act(v,hm))]
        assert min(r)>=0 and done.isdisjoint(map(int,r))
        done.update(map(int,r))
        B.append(np.bincount(r,minlength=n))
B = np.array(B,dtype=np.int32)
assert (sum(sizes),A.shape,B.shape)==(2627625,(1213,1213),(34,1213))
assert np.all(A.sum(1)==120) and np.all(B.sum(1)==120)
print("Rebuilt A,B:",A.shape,B.shape,flush=True)

# Work with f directly: every required stabilizer divisor is a 5-adic
# unit, so this is equivalent to working with f_i=D_i*x_i at 5.
# Keep row provenance modulo 5**6 to certify any obstruction found.
def lift_test(C,r,p=5,k=6):
    q = p**k
    M = (np.column_stack((C,r)) % q).astype(np.int32)
    nr,nc = C.shape
    W = np.eye(nr,dtype=np.int32)
    pos = 0
    stages = []
    for level in range(k):
        start = pos
        for j in range(pos,nc):
            nz = np.flatnonzero(M[pos:,j]%p)
            if not len(nz):
                continue
            i = pos+int(nz[0])
            if j != pos:
                M[:,[pos,j]] = M[:,[j,pos]]
            if i != pos:
                M[[pos,i]] = M[[i,pos]]
                W[[pos,i]] = W[[i,pos]]
            d = pow(int(M[pos,pos]),-1,q)
            M[pos,pos:] = M[pos,pos:]*d % q
            # At this level W*C is p**level times the residual row.
            W[pos] = W[pos]*d % (p**k)
            ii = np.flatnonzero(M[pos+1:,pos])+pos+1
            for b in range(0,len(ii),64):
                s = ii[b:b+64]
                coeff = M[s,pos,None].copy()
                M[s,pos:] = (M[s,pos:]-coeff*M[pos,pos:])%q
                W[s] = (W[s]-coeff*W[pos])%(p**k)
            pos += 1
        assert np.all(M[pos:,pos:nc]%p == 0)
        bad = np.flatnonzero(M[pos:,-1]%p)
        stages.append((level,pos-start,len(bad)))
        if len(bad):
            i = pos+int(bad[0])
            mod = p**(level+1)
            w = W[i].astype(np.int64)%mod
            assert np.all((w@C)%mod==0) and int(w@r)%mod!=0
            print("obstruction modulus, residual, row-combination support:",
                  mod,int(w@r)%mod,np.count_nonzero(w),flush=True)
            print("certificate (row index, multiplier):",
                  [(int(j),int(w[j])) for j in np.flatnonzero(w)],flush=True)
            break
        if not np.any(M[pos:,pos:]):
            break
        M[pos:,pos:] //= p
        q //= p
    print("stages (valuation, pivots, inconsistent rows):",stages,flush=True)
    return stages

C = np.vstack((A,B))
r = np.full(len(C),U//2,dtype=np.int64)
stages = lift_test(C,r)
print("highest tested modulus",5**6,
      "inconsistent",any(s[2] for s in stages))
```
