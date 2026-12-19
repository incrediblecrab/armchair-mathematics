```python
import numpy as np
from itertools import combinations
from math import prod
from collections import Counter

N = 80
p, q = 167772161, 7
p2, q2 = 998244353, 3
assert N * (p - 1)**2 < 2**63
w = np.array([0] + [pow((1-pow(q,i,p)) % p, -1, p) for i in range(1,N+1)], dtype=np.int64)

def edges(T):
    a,b,c,e,d = T
    E = [(i,i+1) for i in range(d)]
    v = d+1
    for hub,length in ((0,a),(0,b),(d,c),(d,e)):
        u = hub
        for _ in range(length):
            E.append((u,v))
            u,v = v,v+1
    return E

def rooted_value(T, Q, P):
    E = edges(T)
    n = len(E)+1
    W = [0]+[pow((1-pow(Q,i,P)) % P,-1,P) for i in range(1,n+1)]
    adj = [[] for _ in range(n)]
    for x,y in E:
        adj[x].append(y)
        adj[y].append(x)
    def visit(x,parent):
        f = [0,1]
        for y in adj[x]:
            if y == parent:
                continue
            g,sg = visit(y,x)
            h = [0]*(len(f)+len(g)-1)
            for i,fi in enumerate(f):
                h[i] += fi*sg
                for j in range(1,len(g)):
                    h[i+j] -= fi*g[j]
            f = [z % P for z in h]
        return f,sum(x*y for x,y in zip(f,W)) % P
    return visit(0,-1)[1]

def unpack(code,n):
    a,b,c,e = [(code >> shift) & 127 for shift in (21,14,7,0)]
    return (a,b,c,e,n-1-a-b-c-e)

# B[l] has one row F_(a,b) for each side of l=1+a+b vertices.
arm = [np.array([1],dtype=np.int64)]
f = np.array([0,1],dtype=np.int64)
for j in range(1,N-2):
    g = (-f) % p
    g[0] = (f @ w[:j+1]) % p
    arm.append(g)
    f = np.r_[np.int64(0),g]

B, ids, J = {}, {}, {}
for l in range(3,N-2):
    aa = np.arange(1,(l-1)//2+1,dtype=np.int64)
    bb = l-1-aa
    ids[l] = (aa << 7) + bb
    B[l] = np.stack([np.r_[np.int64(0),np.convolve(arm[a],arm[b]) % p] for a,b in zip(aa,bb)])
    if 2*l > N:
        continue
    h = B[l]
    for t in range(N-2*l+1):
        m = l+t
        lim = N-m
        sh = (h @ w[:m+1]) % p
        # The edge join evaluates L(h)L(g)-L(hg).
        hank = np.lib.stride_tricks.sliding_window_view(w,m+1).T
        J[l,t] = (sh[:,None]*w[None,:lim+1] - (h @ hank) % p) % p
        h = np.column_stack((np.zeros(len(h),dtype=np.int64),sh,(-h[:,1:]) % p))

trees = pairs = ties = 0
checkprod = 1
matched = []
for n in range(6,N+1):
    vals, codes = [], []
    for l in range(3,n//2+1):
        for r in range(l,n-l+1):
            t = n-l-r
            V = (J[l,t][:,:r+1] @ B[r].T) % p
            C = (ids[l][:,None] << 14) + ids[r][None,:]
            if l == r:
                ij = np.triu_indices(len(ids[l]))
                V,C = V[ij],C[ij]
            vals.append(V.ravel())
            codes.append(C.ravel())
    v,c = np.concatenate(vals),np.concatenate(codes)
    order = np.argsort(v,kind="stable")
    v,c = v[order],c[order]
    count = len(v)
    trees += count
    pairs += count*(count-1)//2
    if n <= 11:
        assert all(rooted_value(unpack(int(z),n),q,p) == int(y) for z,y in zip(c,v))
    starts = np.flatnonzero((v[:-1] == v[1:]) & np.r_[True,v[:-2] != v[1:-1]])
    nt = 0
    for i in starts:
        j = i+2
        while j < count and v[j] == v[i]:
            j += 1
        group = [unpack(int(z),n) for z in c[i:j]]
        vs = [rooted_value(T,q2,p2) for T in group]
        for u,h in combinations(range(len(group)),2):
            diff = (vs[u]-vs[h]) % p2
            nt += 1
            if diff:
                checkprod = checkprod*diff**2 % p2
            else:
                matched.append((group[u],group[h],edges(group[u]),edges(group[h])))
    ties += nt
    if n % 10 == 0:
        print("order, trees, first-point tied pairs:",n,count,nt,flush=True)

print("total trees, same-order pairs, first-point tied pairs, two-point tied pairs:",trees,pairs,ties,len(matched))
print("product of nonzero squared second-point differences mod",p2,":",checkprod)
print("two-point survivors (parameters and edge lists):",matched)
```
