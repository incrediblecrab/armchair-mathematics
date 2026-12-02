```python
from functools import cache
from hashlib import sha256
import numpy as np
import sympy as sp

# Extend the equal-order switch's first necessary test to piece orders
# 20--23. At r=5a, equality requires S_A(zeta)=S_B(zeta). Test two
# primitive r-th roots in different prime fields on every free piece.
@cache
def inventories(n, lo, hi):
    if n == 0:
        return ((),)
    return tuple((s,)+tail for s in range(lo, min(n, hi)+1)
                 for tail in inventories(n-s, s, hi))

root_counts = (0,1,1,2,4,9,20,48,115,286,719,1842)
free_counts = {20:823065, 21:2144505, 22:5623756, 23:14828074}

class Field:
    def __init__(self, a, lower):
        r = 5*a
        k = (lower+r-1)//r
        while not sp.isprime(k*r+1):
            k += 1
        self.p = p = k*r+1
        self.z = z = pow(int(sp.primitive_root(p)), k, p)
        assert pow(z,r,p)==1 and all(pow(z,r//h,p)!=1 for h in sp.factorint(r))
        assert (a+1)*(p-1)**2 < 2**63
        self.w = np.array([0]+[pow(1-pow(z,j,p),-1,p) for j in range(1,a+1)],
                          dtype=np.int64)
        self.child = {}
        self.memo = {}
        # For a rooted U store the polynomial S_U-B_U(t). At a new
        # root, B(t)=t times the product of these child polynomials.
        for s in range(1,a//2+1):
            F = np.concatenate([self.forest(inv)[0]
                                for inv in inventories(s-1,1,s-1)])
            assert F.shape == (root_counts[s],s)
            C = np.empty((len(F),s+1),dtype=np.int64)
            C[:,0] = (F @ self.w[1:s+1]) % p
            C[:,1:] = (-F) % p
            self.child[s] = C

    def forest(self, inv):
        if inv not in self.memo:
            if not inv:
                out = np.ones((1,1),dtype=np.int64),None,None
            elif len(inv)==1:
                b = self.child[inv[0]]
                idx = np.arange(len(b))
                out = b,idx,idx
            else:
                h,first,last = self.forest(inv[:-1])
                b = self.child[inv[-1]]
                idx = np.arange(len(b))
                if inv[-2]==inv[-1]:
                    i,j = np.nonzero(last[:,None]<=idx)
                else:
                    i,j = np.repeat(np.arange(len(h)),len(b)),np.tile(idx,len(h))
                v,w = h[i],b[j]
                H = np.zeros((len(i),sum(inv)+1),dtype=np.int64)
                for k,col in enumerate(w.T):
                    H[:,k:k+v.shape[1]] += v*col[:,None]
                out = H % self.p,first[i],j
            self.memo[inv] = out
        return self.memo[inv]

    def product_matrix(self, a, inv):
        if inv is None:
            # Centroid edge: S_U S_V - L(B_U B_V), unordered halves.
            b = self.child[a//2]
            s = a//2
            H = np.zeros((s+1,s+1),dtype=np.int64)
            H[0,0] = 1
            H[1:,1:] = (-self.w[np.add.outer(np.arange(1,s+1),
                                             np.arange(1,s+1))]) % self.p
            idx = np.arange(len(b))
            return (b @ H) % self.p,b,idx,idx
        # Unique centroid: pair two forests and apply L(t^(1+i+j)).
        cuts = [0]+np.cumsum(inv).tolist()
        u = min(range(len(cuts)),key=lambda i:abs(2*cuts[i]-(a-1)))
        l,_,last = self.forest(inv[:u])
        b,first,_ = self.forest(inv[u:])
        H = self.w[1+np.add.outer(np.arange(l.shape[1]),np.arange(b.shape[1]))]
        boundary = 0<u<len(inv) and inv[u-1]==inv[u]
        return (l @ H) % self.p,b,last if boundary else None,first

def run(a):
    F,G = Field(a,300_000_000),Field(a,500_000_000)
    assert F.p != G.p
    keys = np.empty(free_counts[a],dtype=np.int64)
    pos = 0
    cases = inventories(a-1,1,(a-1)//2) + ((None,) if a%2==0 else ())
    for inv in cases:
        l,b,last,first = F.product_matrix(a,inv)
        m,c,_,_ = G.product_matrix(a,inv)
        step = max(1,160000//len(b))
        for i in range(0,len(l),step):
            v = ((l[i:i+step] @ b.T)%F.p)*G.p + ((m[i:i+step] @ c.T)%G.p)
            if last is not None:
                v = v[last[i:i+step,None] <= first]
            v = v.ravel()
            keys[pos:pos+len(v)] = v
            pos += len(v)
    assert pos==free_counts[a]
    keys.sort()
    duplicates = []
    first_ties = double_ties = 0
    for i in range(1,len(keys),200000):
        stop = min(i+200000,len(keys))
        x,y = keys[i-1:stop-1],keys[i:stop]
        first_ties += int(np.count_nonzero(x//G.p==y//G.p))
        same = x==y
        double_ties += int(np.count_nonzero(same))
        if len(duplicates)<10:
            duplicates.extend(x[same][:10-len(duplicates)].tolist())
    print("order,free pieces, (prime,root) x2, adjacent first-field ties, "
          "adjacent joint ties, sorted packed int64-le SHA256:",
          a,pos,(F.p,F.z),(G.p,G.z),first_ties,double_ties,
          sha256(keys.astype('<i8',copy=False)).hexdigest(),flush=True)
    if duplicates:
        print("first duplicate residue pairs:",[divmod(v,G.p) for v in duplicates])

for a in free_counts:
    run(a)
```
