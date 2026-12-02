```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Exhaust the missing odd count 41/64, not just the densest periodic masks.
# Even fibers are arbitrary subsets, with no bound on refinement depth.
start = monotonic()

def rotate(x,k,L):
    k &= L-1
    return ((x<<k) & ((1<<L)-1)) | (x>>(L-k))

@lru_cache(None)
def cycles(L,w):
    if not 0 <= w <= 2*L//3:
        return ()
    holes = L-w
    found = set()
    for misses in combinations_with_replacement(range(holes),2*holes-w):
        runs = [2]*holes
        for j in misses:
            runs[j] -= 1
        if min(runs)<0:
            continue
        x = 0
        for r in runs:
            x = (x<<(1+r)) | ((1<<r)-1)
        if x not in found:
            for j in range(L):
                found.add(rotate(x,j,L))
    return sorted(found)

def masks(M,m,s):
    L = M//s
    mx = 2*L//3
    if s==1:
        yield from cycles(L,m)
        return
    assert s==2
    @lru_cache(None)
    def spread(w):
        return [sum(((a>>j)&1)<<(2*j) for j in range(L)) for a in cycles(L,w)]
    for w in range(m-mx,mx+1):
        for a,b in product(spread(w),spread(m-w)):
            yield a | (b<<1)

def run(M,m,s):
    q = 2*M
    allq = (1<<q)-1
    inv3 = pow(3,-1,q)
    target = 5*q//4-2*m
    table = []
    for base in range(0,M,8):
        t = [0]*256
        for j in range(8):
            i = base+j
            a = 2*i+1
            v = ((1<<a) | (1<<(q+(-a)%q)) | (1<<(2*q+(inv3*a)%q))
                 | (1<<(3*q+(-i)%M)))
            for h in range(1<<j):
                t[h+(1<<j)] = t[h]|v
        table.append(t)
    def R(x,k):
        k &= q-1
        return ((x<<k)&allq) | (x>>(q-k))
    def double(x):
        return x | (x<<M)
    def positions(x):
        while x:
            t = x & -x
            yield t.bit_length()-1
            x ^= t

    stats = Counter()
    worst = (-1,None)
    witness = None
    forced = (1<<s)|(1<<(2*s))
    for num,H in enumerate(masks(M,m,s),1):
        v,h = 0,H
        for t in table:
            v |= t[h&255]
            h >>= 8
        O,negO,O3,negH = v&allq,(v>>q)&allq,(v>>(2*q))&allq,v>>(3*q)
        # three(a,b,c): all four odd slots exist when the three even
        # pair sums have half-classes a,b,c. Inverting the three pair
        # equations gives a+b-c, a+c-b, b+c-a, a+b+c modulo q.
        dead = O&O3
        for p in (s,2*s):
            dead |= O & R(negO,2*p) & R(O,-2*p)          # three(p,p,a)
            if (O>>p)&1:                                # three(a,a,p)
                dead |= double(rotate(H,(p+1)//2,M) & rotate(H,-(p-1)//2,M))
        dead |= R(negO,3*s)&R(O,s)&R(O,-s)&R(O,-3*s)  # three(s,2s,a)
        if dead & forced:
            stats['fixed pair impossible'] += 1
            continue

        domains = {}
        for p in (s,2*s):
            D = H & rotate(H,-p,M)
            # If t=2p is selected, A intersect (A-t) is sum-free.
            # Its odd classes D forbid an even member in D+D or D-D.
            # Thus d[a]+d[a+p]<=1 throughout this bit mask of a's.
            Z = (negH & rotate(negH,p,M)) | rotate(D,1,M)
            U = 0
            for i in positions(D):
                U |= rotate(Z,i,M)
            if p==s and (U>>s)&1:                        # actual e,2e present
                break
            domains[p] = double(U)
            domains[-p] = R(domains[p],p)
        else:
            live = allq ^ dead
            left = right = live
            def match(k,B):
                nonlocal left,right
                src = left & R(right,-k) & B
                left ^= src
                right ^= R(src,k)
            for k,B in domains.items():
                match(k,B)
            bound = live.bit_count()+left.bit_count()    # twice the upper bound
            if bound<=2*target:
                stats['link matching'] += 1
            else:
                def edges(k):
                    # Edges a -> a+k from three(a,a,a+k) and its reverse.
                    B = (R(O,-k)&R(O,k)&R(O3,-inv3*k))
                    B |= O & R(O,-2*k) & R(O3,-2*inv3*k)
                    for p in (s,2*s):                    # three(a,a+k,p)
                        if (O>>((p-k)%q)) & (O>>((p+k)%q)) & 1:
                            B |= double(rotate(H,-((k-p-1)//2),M) &
                                        rotate(H,-((k+p-1)//2),M))
                    return B | domains.get(k,domains.get(k-q,0))
                for k in range(1,q):
                    match(k,edges(k))
                    bound = live.bit_count()+left.bit_count()
                    if bound<=2*target:
                        break
                if bound<=2*target:
                    stats['additional pair-sum matching'] += 1
                elif stats['exact matching']+stats['unresolved']<100:
                    import numpy as np
                    from scipy.sparse import csr_matrix
                    from scipy.sparse.csgraph import maximum_bipartite_matching
                    a_idx,b_idx = [],[]
                    for k in range(1,q):
                        for a in positions(live&R(live,-k)&edges(k)):
                            a_idx.append(a)
                            b_idx.append((a+k)%q)
                    mat = csr_matrix((np.ones(len(a_idx),dtype=bool),(a_idx,b_idx)),
                                     shape=(q,q))
                    bound = 2*live.bit_count()-int((maximum_bipartite_matching(mat)>=0).sum())
                    stats['exact matching' if bound<=2*target else 'unresolved'] += 1
                else:
                    stats['unresolved'] += 1
            if bound>worst[0]:
                worst = bound,hex(H)
            if bound>2*target and witness is None:
                witness = hex(H)
            continue
        stats['fixed pair impossible'] += 1

    print('period, odd count, normalized e:',q,m,2*s,
          'masks:',sum(stats.values()),'outcomes:',dict(stats),
          'twice required even sum >',2*target,'largest certified bound and mask:',worst,
          'first unresolved (not a counterexample):',witness,flush=True)

for M,m in [(64,41),(64,42),(128,85),(256,170),(512,341)]:
    s = 1
    while s<=M:
        if s*(2*(M//s)//3)>=m:
            assert s in (1,2)
            if monotonic()-start<225:
                run(M,m,s)
        s *= 2
```
