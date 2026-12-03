```python
from itertools import product
from functools import lru_cache, reduce
from math import gcd, lcm
from collections import Counter
import numpy as np

# Independent small-m check, including empty rows. No Kneser bound:
# use whole row cosets and the two-set pigeonhole bound. If inconclusive,
# split stride classes, then use exact cyclic sumsets for fixed strides.
def check(n,u):
    d = (1,2,3)*2
    C = tuple(min(4*n//5,n//v) for v in d)
    y = (1,2,3,u,2*u,3*u)
    target = 2*n+1
    div = [t for t in range(1,n+1) if n%t == 0]
    ks = []
    for a in product(*(range(v+1) for v in C[:4])):
        r = n-sum(a)
        z = (-pow(u,-1,n)*sum(i*j for i,j in zip(y,a))-2*r)%n
        if 0<=z<=C[5] and 0<=r-z<=C[4]:
            ks.append(a+(r-z,z))
    K = np.array(ks,dtype=np.int32)
    @lru_cache(None)
    def ways(widths,total):
        if not widths: return int(total==0)
        if total<0 or sum(widths)<total: return 0
        return sum(ways(widths[1:], total-i)
                   for i in range(min(total,widths[0])+1))
    def volume(A,Z):
        return ways(tuple(z-a for a,z in zip(A,Z)),target-sum(A))
    def pools(A):
        return tuple(tuple(g for g in div if g%di==0 and g*l<=n)
                     for di,l in zip(d,A))
    def fast(k,w,lo,G):
        if not len(k): return False
        H = np.ones(len(k),dtype=np.int32)
        for t in div[1:]:
            orders = [[t//gcd(t,g) for g in pool] for pool in G]
            mn = np.array([min(o) for o in orders])
            mx = np.array([max(o) for o in orders])
            # Project to C_t. A whole nontrivial coset in one row,
            # or two row supports whose sizes sum to >t, makes the
            # projected sumset periodic. So t is not the stabilizer index.
            coset = ((mn>1)&(w>=mx-1)).any(axis=1)
            sizes = np.sort(1+np.minimum(w,mn-1),axis=1)
            excl = coset | (sizes[:,-1]+sizes[:,-2]>t)
            H = np.where(excl,H,np.lcm(H,t))
        # The true index divides H. Force one sum to lie in H*C_n,
        # regardless of starts, hence in the stabilizer, giving sum zero.
        h = H[:,None]
        q = h//np.gcd(h,[reduce(gcd,pool) for pool in G])
        return bool((((k*d)%h==0)&((-lo)%q<=w)).all(axis=1).any())
    stats = Counter()
    direct = Counter()
    ALL = (1<<n)-1
    def exact(k,w,lo,G):
        # Strides +/-v give the same row family when starts vary.
        V = [tuple(v for v in range(n//2+1) if gcd(n,v) in g) for g in G]
        for stride in product(*V):
            found = False
            for kk,ww,ss in zip(k.tolist(),w.tolist(),lo.tolist()):
                h = gcd(n,*(di*ki for di,ki in zip(d,kk)))
                needed = sum(1<<j for j in range(0,n,h))
                mask = 1
                for v,s,width in zip(stride,ss,ww):
                    new = 0
                    for a in range(s,s+min(width+1,n//gcd(v,n))):
                        shift = v*a%n
                        new |= ((mask<<shift)&ALL)|(mask>>(n-shift))
                    mask = new
                    if mask==ALL: break
                if mask&needed==needed:
                    found = True
                    break
            direct["stride classes"] += 1
            if not found: return False
        return True
    def split(k,w,lo,G):
        if fast(k,w,lo,G): return True
        i = max(range(6), key=lambda i:len(G[i]))
        if len(G[i])==1:
            direct["gcd leaves"] += 1
            return exact(k,w,lo,G)
        return all(split(k,w,lo,G[:i]+((g,),)+G[i+1:]) for g in G[i])
    stack = [((0,)*6,C)]
    while stack:
        A,Z = stack.pop()
        sa,sz = sum(A),sum(Z)
        if sa>target or sz<target: continue
        A,Z = (tuple(max(a,target-sz+z) for a,z in zip(A,Z)),
               tuple(min(z,target-sa+a) for a,z in zip(A,Z)))
        k = K[(K<=A).all(axis=1)]
        w,lo = k*(np.array(A)-k),k*(k-1)//2
        G = pools(A)
        if fast(k,w,lo,G):
            stats["all strides together"] += volume(A,Z)
        elif A==Z:
            assert split(k,w,lo,G), (n,u,A)
            stats["stride split"] += 1
        else:
            i = max(range(6),key=lambda j:Z[j]-A[j])
            mid = (A[i]+Z[i])//2
            stack.append((A,Z[:i]+(mid,)+Z[i+1:]))
            stack.append((A[:i]+(mid+1,)+A[i+1:],Z))
    total = volume((0,)*6,C)
    assert sum(stats.values())==total
    print("n,u,profiles,positive lengths,all lengths:",n,u,len(K),
          volume((1,)*6,C),total,"certified lengths:",dict(stats),
          "direct fallback:",dict(direct),flush=True)

for n,u in [(12,-1),(24,5)]:
    check(n,u)
```
