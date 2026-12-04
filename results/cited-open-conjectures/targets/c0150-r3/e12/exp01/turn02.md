```python
import numpy as np
from sympy import isprime, primitive_root
from functools import lru_cache

N = 80
@lru_cache(None)
def field(k):
    p = (150_000_000 // k)*k + 1
    while not isprime(p):
        p += k
    z = pow(int(primitive_root(p)), (p-1)//k, p)
    assert all(pow(z,i,p) != 1 for i in range(1,k)) and pow(z,k,p) == 1
    assert (N+1)*(p-1)**2 < 2**63
    return p,z

@lru_cache(maxsize=6)
def sides(k,sub):
    p,z = field(k)
    lim = min(N,2*k-1)
    w = np.array([0]+[sub if i == k else pow((1-pow(z,i,p)) % p,-1,p)
                      for i in range(1,lim+1)],dtype=np.int64)
    arm = [np.array([1],dtype=np.int64)]
    for i in range(1,lim-2):
        f = np.r_[np.int64(0),arm[-1]]
        g = (-f) % p
        g[0] = (f @ w[:i+1]) % p
        arm.append(g)
    B = {}
    for l in range(3,lim-2):
        B[l] = np.stack([np.r_[np.int64(0),np.convolve(arm[a],arm[l-1-a]) % p]
                         for a in range(1,(l-1)//2+1)])
    return w,B

def grid(n,k,sub,with_codes=False):
    p,_ = field(k)
    w,B = sides(k,sub)
    out,ids = [],[]
    for l in range(3,n//2+1):
        h = B[l]
        for t in range(n-2*l+1):
            m = l+t
            r = n-m
            sh = (h @ w[:m+1]) % p
            hank = np.lib.stride_tricks.sliding_window_view(w[:n+1],m+1).T
            J = (sh[:,None]*w[None,:r+1] - (h @ hank) % p) % p
            V = (J @ B[r].T) % p
            if with_codes:
                a = np.arange(1,len(h)+1,dtype=np.int64)
                c = np.arange(1,len(B[r])+1,dtype=np.int64)
                C = (((a<<7)+(l-1-a))[:,None]<<14) + ((c<<7)+(r-1-c))[None,:]
            if l == r:
                ij = np.triu_indices(len(h))
                V = V[ij]
                if with_codes: C = C[ij]
            out.append(V.ravel())
            if with_codes: ids.append(C.ravel())
            h = np.column_stack((np.zeros(len(h),dtype=np.int64),sh,(-h[:,1:]) % p))
    return np.concatenate(out),np.concatenate(ids) if with_codes else None

def decode(x,n):
    a,b,c,e = [(int(x)>>t)&127 for t in (21,14,7,0)]
    return (a,b,c,e,n-1-a-b-c-e)

def residue_one(T,k):
    a,b,c,e,d = T
    p,_ = field(k)
    res = []
    for sub in (0,1):
        w,B = sides(k,sub)
        f = B[1+a+b][a-1]
        g = B[1+c+e][c-1]
        for j in range(d-1):
            f = np.r_[np.int64(0),(f @ w[:len(f)]) % p,(-f[1:]) % p]
        fg = np.convolve(f,g) % p
        res.append((int(f @ w[:len(f)]) % p)*(int(g @ w[:len(g)]) % p)
                   - int(fg @ w[:len(fg)]))
    return (res[1]-res[0]) % p

def pairs_in(groups):
    return sum(len(x)*(len(x)-1)//2 for x in groups)

def groups_by(v):
    o = np.argsort(v,kind="stable")
    u = v[o]
    cuts = np.r_[0,np.flatnonzero(u[1:] != u[:-1])+1,len(u)]
    return [o[cuts[j]:cuts[j+1]] for j in np.flatnonzero(np.diff(cuts)>1)]

tot1 = tot2 = rem = trees = 0
examples = []
for n in range(6,N+1):
    k0 = n//2+1
    p,z = field(k0)
    v0,ids = grid(n,k0,0,True)
    v1,_ = grid(n,k0,1)
    v = (v1-v0) % p
    if n <= 14:
        assert all(residue_one(decode(x,n),k0)==int(y) for x,y in zip(ids,v))
    groups = groups_by(v)
    trees += len(v)
    first = pairs_in(groups)
    tot1 += first
    second = 0
    for k in range(k0+1,n):
        if not groups: break
        if sum(map(len,groups)) > max(150,len(v)//70):
            u0,_ = grid(n,k,0)
            u1,_ = grid(n,k,1)
            u = (u1-u0) % field(k)[0]
            groups = [g[h] for g in groups for h in groups_by(u[g])]
        else:
            ng = []
            for g in groups:
                buckets = {}
                for i in g:
                    y = residue_one(decode(ids[i],n),k)
                    buckets.setdefault(y,[]).append(i)
                ng.extend(np.array(b) for b in buckets.values() if len(b)>1)
            groups = ng
        if k == k0+1:
            second = pairs_in(groups)
    tot2 += second
    left = pairs_in(groups)
    rem += left
    if left and len(examples)<12:
        for g in groups[:3]:
            examples.append((n,[decode(ids[i],n) for i in g[:6]]))
    if n%10 == 0 or (left and n <= 30):
        print("n, trees, ties after nearest pole / two / all:",n,len(v),first,second,left,flush=True)
print("totals trees, first-pole ties, two-pole ties, all-pole ties:",trees,tot1,tot2,rem)
print("first all-large-pole survivors:",examples)
```
