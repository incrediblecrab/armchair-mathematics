```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Test actual completions in which EVERY spoke of the same dominating star
# has a residual hole. After the contact move, compare keeping both anchors,
# choosing one permanent anchor after seeing the reply, allowing the retained
# anchor to change, and releasing both. Only the last is unrestricted.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def experiment(m, S, h, doubled):
    base = [sum(1 << (x ^ s) for s in S) for x in range(m)]
    assert all(x == 0 or base[0] >> x & 1 or base[x] & base[0] for x in range(m))
    outside = list(bits(((1 << m)-1) & ~(base[0] | 1)))
    holes = next(H for k in range(1,len(outside)+1) for H in combinations(outside,k)
                 if all(any(not (base[s] >> x & 1) for x in H) for s in S))
    bags = []
    n = 0
    for x in range(m):
        size = h if x in holes else (2 if doubled else 1)
        bags.append(list(range(n,n+size)))
        n += size
    assert n <= 63
    bagmask = [sum(1 << v for v in B) for B in bags]
    A = [0]*n
    for x,B in enumerate(bags):
        cross = sum(bagmask[y] for y in bits(base[x]))
        for j,v in enumerate(B):
            A[v] = cross
            if x in holes:
                A[v] |= (1 << B[(j-1)%h]) | (1 << B[(j+1)%h])
    N = [v | 1 << i for i,v in enumerate(A)]
    full = (1 << n)-1
    def reach(X):
        z = 0
        for i in bits(X): z |= N[i]
        return z
    comp = 1
    while comp != reach(comp): comp = reach(comp)
    assert comp == full and all(all(A[j] >> i & 1 for j in bits(A[i])) for i in range(n))
    def path(last,left,depth):
        nxt = A[last] & left
        if depth == 5: return nxt.bit_count()
        return sum(path(j,left & ~A[last],depth+1) for j in bits(nxt))
    p6 = sum(path(i,full ^ (1 << i),1) for i in range(n))//2
    assert p6 == 0
    a = bags[0][0]
    Q = [a]+[bags[s][0] for s in S]
    assert reach(sum(1 << q for q in Q)) == full
    lut = [np.array([reach((v << j) & full) for v in range(256)],dtype=np.uint64)
           for j in range(0,n,8)]
    nbs = [list(bits(x)) for x in N]
    setup = {}
    for k in (2,3):
        I = np.indices((n,)*k,dtype=np.int16)
        cover = np.zeros((n,)*k,dtype=np.uint64)
        for t in I: cover |= np.array(N,dtype=np.uint64)[t]
        setup[k] = (I,np.uint64(full)^cover,
                    tuple(zip(*combinations_with_replacement(range(n),k))))
    def game(k, guards=(), either=False, summary=False):
        I,safe,canon = setup[k]
        ok = np.ones(safe.shape,dtype=bool)
        if either: ok[:] = False
        for u in guards:
            B = (I==u).any(axis=0)
            if either: ok |= B
            else: ok &= B
        T = np.where(ok,safe,np.uint64(0))
        hist = []
        while True:
            if summary: hist.append(sum(int(x).bit_count() for x in T[canon]))
            V = np.zeros(T.shape,dtype=np.uint64)
            for i,L in enumerate(lut): V |= L[(T >> (8*i)) & 255]
            V[~ok] = np.uint64(full)
            for axis in range(k):
                W = np.moveaxis(V,axis,0)
                V = np.moveaxis(np.stack([np.bitwise_and.reduce(W[js],axis=0)
                                          for js in nbs]),0,axis)
            U = T & V
            if np.array_equal(U,T): break
            T = U
        if summary:
            print("  unrestricted",k,"rounds",hist,"fixed nonempty openings",
                  np.count_nonzero(T[canon]),"/",len(T[canon]),flush=True)
        return T
    print("base",m,"differences",S,"hole order",h,"hole bags",holes,
          "other bag size",2 if doubled else 1,"n",n,
          "edges",sum(map(int.bit_count,A))//2,"induced P6",p6,flush=True)
    game(2,summary=True)
    free = game(3,summary=True)
    keep_a = game(3,(a,))
    histogram = Counter()
    witnesses = {}
    for s,b in zip(S,Q[1:]):
        safe = full & ~(N[a] | N[b])
        H = next(bagmask[x] for x in holes if not (bagmask[x] & ~safe))
        both = game(3,(a,b))
        keep_b = game(3,(b,))
        swap = game(3,(a,b),either=True)
        C = (a,b,Q)
        tables = [[int(v) for v in T[C]] for T in (both,keep_a,keep_b,swap,free)]
        failures = [0]*4
        for r in bits(safe):
            contacts = [j for j,q in enumerate(Q) if A[r] >> q & 1]
            assert contacts
            RF = [N[r] & tables[i][j] for i in () for j in ()]
            modes = (tables[0],[x&y for x,y in zip(tables[1],tables[2])],
                     tables[3],tables[4])
            for i,T in enumerate(modes):
                if all(N[r] & T[j] for j in contacts):
                    failures[i] |= 1 << r
            for j in contacts:
                assert not (tables[0][j] >> r & 1)  # a pass is not safe
        assert all(not (v & ~u) for u,v in zip(failures,failures[1:]))
        result = tuple(v.bit_count() for v in failures)
        histogram[result] += 1
        if result not in witnesses:
            witnesses[result] = (s,list(bits(H)),
                                 [next(bits(v),None) for v in failures])
    print("  forced-contact failure counts (both, choose permanent, switchable, free)",
          "-> spoke multiplicity",dict(histogram),
          "representatives (base spoke, residual hole, first failing vertices)",witnesses,
          flush=True)

for m,S,doubled in ((16,(1,2,4,8,15),True),
                    (32,(1,2,4,8,15,16,23,25,26,28),False)):
    for h in (4,5,6):
        experiment(m,S,h,doubled)
```
