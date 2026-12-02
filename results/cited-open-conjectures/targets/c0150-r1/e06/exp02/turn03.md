```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
import numpy as np

p = 998244353
N = 15
kids, size = [()], [1]
lo, hi, blocks = {1: 0}, {1: 1}, {}
for n in range(2, N + 1):
    lo[n] = len(kids)
    blocks[n] = []
    for s in range(1, n):
        tail, limb = [], []
        for t in range(lo[n-s], hi[n-s]):
            lower = max(lo[s], kids[t][-1] if kids[t] else 0)
            for u in range(lower, hi[s]):
                kids.append(kids[t] + (u,))
                size.append(n)
                tail.append(t - lo[n-s])
                limb.append(u - lo[s])
        if tail:
            blocks[n].append((s, np.array(tail), np.array(limb)))
    hi[n] = len(kids)

idx = {c:t for t,c in enumerate(kids)}
assert len(idx) == len(kids)
assert [hi[n]-lo[n] for n in range(1,N+1)] == [
    1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811]

@cache
def free(t):
    if not kids[t]:
        return t
    u = kids[t][-1]
    if 2*size[u] < size[t]:
        return t
    other = idx[kids[t][:-1]]
    moved = idx[tuple(sorted(kids[u] + (other,)))]
    return min(t,moved) if 2*size[u] == size[t] else free(moved)

@cache
def code(t):
    return "(" + "".join(sorted(code(u) for u in kids[t])) + ")"

# Distinct root orbits in one free tree with isomorphic root-deletion forests.
sites = []
site_counts = []
for n in range(1,N+1):
    groups = defaultdict(list)
    for t in range(lo[n],hi[n]):
        groups[free(t),tuple(sorted(free(u) for u in kids[t]))].append(t)
    old = len(sites)
    for g in groups.values():
        sites.extend(combinations(g,2))
    site_counts.append(len(sites)-old)
del groups
print("rooted contexts:",len(kids),"same-tree deletion-site pairs by order 1..15:",site_counts,flush=True)

end = {1:0}
for n in range(2,13):
    end[n] = idx[(end[n-1],)]
paths, labels = [], []
for n in range(1,13):
    for r in range((n-1)//2+1):
        arms = tuple(sorted(end[a] for a in (r,n-1-r) if a))
        paths.append(idx[arms])
        labels.append((n,r))  # order, distance of root to nearest end
F = len(paths)
assert F == len(set(paths)) == 42
mid3 = idx[(0,0)]
center4 = idx[(0,0,0)]
bundles = [(t,) for t in paths] + [(end[3],center4),(mid3,idx[(mid3,)])]

def mm(A,B):
    out = np.zeros((len(A),B.shape[1]),dtype=np.int64)
    for j in range(0,A.shape[1],8):
        out = (out + (A[:,j:j+8] @ B[j:j+8]) % p) % p
    return out

def evaluate(q):
    w = [0]+[pow(1-pow(q,j,p),-1,p) for j in range(1,55)]
    B, S = {1:np.array([[0,1]],dtype=np.int64)}, {1:np.array([w[1]],dtype=np.int64)}
    for n in range(2,N+1):
        parts = []
        for s,t,u in blocks[n]:
            left = B[n-s][t]
            factor = (-B[s][u]) % p
            factor[:,0] = S[s][u]
            v = np.zeros((len(t),n+1),dtype=np.int64)
            for j in range(s+1):
                v[:,j:j+n-s+1] += left * factor[:,j,None]
            parts.append(v % p)
        B[n] = np.concatenate(parts)
        S[n] = mm(B[n],np.array(w[:n+1],dtype=np.int64)[:,None]).ravel()
    proj = np.zeros((N+1,len(bundles)),dtype=np.int64)
    for h,bundle in enumerate(bundles):
        f = [1]
        for u in bundle:
            n, j = size[u], u-lo[size[u]]
            g = [int(S[n][j])] + [-int(x) for x in B[n][j,1:]]
            v = [0]*(len(f)+len(g)-1)
            for a,x in enumerate(f):
                for b,y in enumerate(g):
                    v[a+b] += x*y
            f = [x%p for x in v]
        for j in range(1,N+1):
            proj[j,h] = sum(x*w[j+k] for k,x in enumerate(f)) % p
    M = np.empty((len(bundles),len(kids)),dtype=np.int64)
    for n in range(1,N+1):
        M[:,lo[n]:hi[n]] = mm(B[n],proj[:n+1]).T
    return M

M,R = map(evaluate,(3,243))
def det(A,i,j,k,l):
    return (int(A[i,k])*int(A[j,l])-int(A[j,k])*int(A[i,l])) % p

for A,(u,v) in zip((M,R),((259059575,668104929),(466800960,167012129))):
    assert det(A,F,F+1,center4,end[4]) == (u-v)%p

def inverses(row):
    return np.fromiter((pow(int(x),-1,p) if x else 0 for x in row),
                       dtype=np.int64,count=len(row))

def ties(x,y,inv):
    key = x*inv % p
    key[y == 0] = p
    zero = (x == 0) & (y == 0)
    key[zero] = p+1
    ix = np.argsort(key,kind="stable")
    v = key[ix]
    for a0 in np.flatnonzero((v[:-1] == v[1:]) & (v[:-1] != p+1)):
        a = int(a0)
        b = a+1
        while b < len(ix) and v[b] == v[a]:
            yield int(ix[a]),int(ix[b])
            b += 1
    for k0 in np.flatnonzero(zero):
        k = int(k0)
        for l in range(len(x)):
            if l != k and (not zero[l] or k < l):
                yield k,l

def sieve(column_groups):
    count = first = both = 0
    delta = 1
    witness = None
    for j,ilist in column_groups:
        inv = inverses(M[j])
        for i in ilist:
            count += comb(len(kids),2)
            for k,l in ties(M[i],M[j],inv):
                assert det(M,i,j,k,l) == 0
                d = det(R,i,j,k,l)
                first += 1
                delta = delta*d*d % p
                if witness is None and d:
                    witness = (i,j,code(k),code(l),d)
                if d == 0:
                    both += 1
                    if both <= 12:
                        print("SURVIVOR columns,C,E:",i,j,code(k),code(l),flush=True)
    return count,first,both,delta,witness

print("pooled contexts, including unequal orders; bundle minors, q3 ties, both, delta243, first q3 tie:",
      sieve([(F+1,[F])]),flush=True)
print("all singleton path swaps (columns indexed by increasing (order,nearest-end distance)):",
      sieve((j,range(j)) for j in range(1,F)),flush=True)

# Separate certificate for the deletion-site subfamily, including order 28.
I,J = np.triu_indices(F,1)
lens = np.array([a for a,r in labels])
stats = {k:[0,1,1,0,0] for k in ("all","n=28")}
example = None
for c,e in sites:
    at28 = 2*size[c]+lens[I]+lens[J] == 28
    Ds = [(A[I,c]*A[J,e]-A[J,c]*A[I,e]) % p for A in (M,R)]
    for name,mask in (("all",np.ones(len(I),dtype=bool)),("n=28",at28)):
        z = stats[name]
        z[0] += int(mask.sum())
        for h,D in enumerate(Ds):
            for d0 in D[mask]:
                d = int(d0)
                z[1+h] = z[1+h]*d*d % p
                z[3+h] += (d == 0)
    if example is None:
        for v in np.flatnonzero(at28):
            i,j = int(I[v]),int(J[v])
            if labels[i][1] == labels[j][1] == 0:
                example = (code(c),code(e),labels[i],labels[j],int(Ds[0][v]),int(Ds[1][v]))
                break
print("deletion sites: count, products of squared determinants at 3 and 243, zero counts:",stats)
print("order-28 deletion-site example C,E,path labels,det3,det243:",example)
```
