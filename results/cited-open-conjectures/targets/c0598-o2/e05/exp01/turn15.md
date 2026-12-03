```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Test whether the two exceptional order-12 residuals actually require
# the ambient maximum-degree bound. Can two cops take over guarding all
# exits from the robber's component, freeing the cop initially held at v?
cores = [
    (738,1413,1610,916,1256,1809,2325,2075,2154,2093,2102,1984),
    (362,1221,1802,661,1256,1809,2579,2330,2213,2156,2102,1984)
]
F = (1 << 12)-1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def components(A,m):
    while m:
        f = c = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u&m&~c
            c |= f
        yield c
        m ^= c

def path6(A):
    def go(x,free,left):
        opts = free & A[x]
        if left==1:
            return bool(opts)
        return any(go(i,free&~A[x],left-1) for i in bits(opts))
    return any(go(x,((1<<len(A))-1)^(1<<x),5) for x in range(len(A)))

def restricted(A,H,k):
    n = len(A)
    B = np.array([a | 1<<i for i,a in enumerate(A)],dtype=np.uint32)
    S = np.full((n,)*k,H,dtype=np.uint32)
    for i in range(k):
        S &= ~B.reshape((1,)*i+(n,)+(1,)*(k-1-i))
    ix = np.array([i for b in B for i in bits(int(b))])
    off = np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    split = n//2
    def tab(bs):
        row = [0]
        for b in bs:
            row += [int(b)|x for x in row]
        return np.array(row,dtype=np.uint32)
    lo,hi = tab(B[:split]),tab(B[split:])
    while True:
        reach = lo[S&((1<<split)-1)] | hi[S>>split]
        for i in range(k):
            reach = np.bitwise_and.reduceat(np.take(reach,ix,axis=i),off,axis=i)
        T = S&reach
        if np.array_equal(T,S):
            return S
        S = T

def dismantling(A,c):
    steps = []
    while c & (c-1):
        for i in bits(c):
            j = next((j for j in bits(A[i]&c) if not ((A[i]|1<<i)&c&~(A[j]|1<<j))),None)
            if j is not None:
                steps.append((i,j))
                c ^= 1<<i
                break
        else:
            return None
    return steps

def guard_pairs(A,ms):
    simple, mobile = [],[]
    for i,j in combinations(range(len(A)),2):
        uncovered = F & ~(A[i]|A[j]|1<<i|1<<j)
        comps = list(components(A,uncovered))
        # A shell vertex x with m=N_H(x) can only provide an exit
        # from a current component L if m meets L. It is already
        # guarded whenever either stationary cop belongs to m.
        if any(m & uncovered and not m & ((1<<i)|(1<<j)) for m in ms):
            continue
        folds = [dismantling(A,c) for c in comps]
        if all(z is not None for z in folds):
            simple.append((i,j,[(tuple(bits(c)),z) for c,z in zip(comps,folds)]))
        elif all(not restricted(A,c,1).all() for c in comps):
            mobile.append((i,j,[tuple(bits(c)) for c in comps]))
    return simple,mobile

for no,A in enumerate(cores,1):
    assert not path6(A)
    root = ext(A,0)
    good = []
    for m in range(1,F+1):
        G = ext(root,m|(1<<12))
        if not path6(G) and restricted(G,F,2).all():
            good.append(m)
    print("Core",no,"all individual masks surviving P6 and confined game:",good)
    s,t = guard_pairs(A,good)
    print("Universal guard-transfer pairs (dismantling / confined mobile win):",
          len(s),len(t),"first witnesses:",s[:1],t[:1])

    # In a particular graph, only the mask types actually present matter.
    # A mixed pair of types that forces BOTH an edge and a nonedge cannot
    # occur. Check every nonempty support, independent of multiplicities.
    pair = {}
    for a,b in combinations_with_replacement(good,2):
        L = ext(root,a|(1<<12))
        pair[a,b] = tuple(e for e in (0,1) if not path6(ext(L,b|(1<<12)|(e<<13))))
    stats = Counter()
    unresolved = []
    for sel in range(1,1<<len(good)):
        ms = tuple(good[i] for i in bits(sel))
        if any(not pair[a,b] for a,b in combinations(ms,2)):
            stats["incompatible support"] += 1
            continue
        s,t = guard_pairs(A,ms)
        if s or t:
            stats["guard transfer wins even with other residual components"] += 1
            continue
        # Alternative if H is the entire residual: dominate all of H
        # and every x with three cops in H. Only v is safe. Move one
        # cop to a known present type, keeping the other two in H.
        # All copies of every type must stay covered, even if the
        # moving cop's own type permits nonadjacent repetitions.
        cert = None
        for c in combinations(range(12),3):
            cm = sum(1<<i for i in c)
            if any(not (m&cm) for m in ms) or (cm|A[c[0]]|A[c[1]]|A[c[2]])!=F:
                continue
            for i in c:
                stay = cm^(1<<i)
                for a in ms:
                    if not a>>i&1:
                        continue
                    if all((m&stay) or pair[min(a,m),max(a,m)]==(1,) or
                           (a==m and not pair[a,a]) for m in ms):
                        cert = (c,i,a)
                        break
                if cert:
                    break
            if cert:
                break
        if cert:
            stats["two-turn win when H is entire residual"] += 1
        else:
            unresolved.append(ms)
    print("Support counts:",dict(stats),"unresolved supports:",unresolved,flush=True)
```
