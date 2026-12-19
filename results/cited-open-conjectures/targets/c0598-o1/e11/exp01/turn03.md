```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Glucose4

# The unresolved placement from turn 2 omitted the star center. Test it
# simultaneously with the other three omissions, allowing arbitrary attachments.
# Search for a base G. Substituting C4 for every vertex then supplies all three
# rooted witnesses at every safe reply, including replies to newly added cops:
# every move projects to a base move, and the entire reply fiber avoids the cops.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def paths6(A):
    V = (1 << len(A))-1
    def grow(p, avail):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        v = p[-1]
        for j in bits(A[v] & avail):
            yield from grow(p+(j,), avail & ~(A[v] | 1<<v))
    for v in range(len(A)):
        yield from grow((v,), V ^ (1<<v))

def base_search(n, seconds):
    end = monotonic()+seconds
    S = Glucose4()
    ids = {}
    def var(key):
        if key not in ids:
            ids[key] = len(ids)+1
        return ids[key]
    def e(i,j):
        assert i != j
        return var(('e',min(i,j),max(i,j)))
    add = S.add_clause
    E = {(i,j):e(i,j) for i,j in combinations(range(n),2)}
    D = range(4)
    for i,j in combinations(D,2):
        add([e(i,j) if i == 0 else -e(i,j)])
    for i in D:
        for j in D:
            add([e(4+i,j) if i == j else -e(4+i,j)])
    for v in range(8,n):
        add([e(v,j) for j in D])
    # Order only the unmarked vertices, by their neighborhood masks on D.
    for v in range(8,n-1):
        for a in range(1,16):
            for b in range(1,a):
                add([(-1 if mask>>j&1 else 1)*e(w,j)
                     for w,mask in ((v,a),(v+1,b)) for j in D])

    # The selector represents a possible witness, not a prescribed new vertex.
    # Different constraints can select the same vertex with arbitrary other edges.
    avoid = {}
    def choices(T):
        T = tuple(sorted(set(T)))
        if T not in avoid:
            z = []
            for v in range(n):
                if v in T:
                    continue
                q = var(('avoid',T,v))
                for t in T:
                    add([-q,-e(t,v)])
                z.append((v,q))
            avoid[T] = z
        return avoid[T]
    for T in combinations(range(n),3):
        add([q for v,q in choices(T)])
    reply = {}
    def reply_choices(i,T):
        key = i,T
        if key not in reply:
            rr = 4+i
            z = []
            for v,q in choices(T):
                if v == rr:
                    z.append(q)
                else:
                    w = var(('reply',i,T,v))
                    add([-w,q])
                    add([-w,e(rr,v)])
                    z.append(w)
            reply[key] = z
        return reply[key]

    cuts = Counter()
    seen = set()
    try:
        while monotonic()<end:
            S.conf_budget(3000)
            ok = S.solve_limited()
            if ok is None:
                continue
            if not ok:
                return 'UNSAT',dict(cuts),None
            pos = {v for v in S.get_model() if v>0}
            A = [0]*n
            for (i,j),v in E.items():
                if v in pos:
                    A[i] |= 1<<j
                    A[j] |= 1<<i
            N = [a|1<<i for i,a in enumerate(A)]
            V = (1<<n)-1
            added = 0
            def ban_pattern(T,extra):
                return [(-1 if A[u]>>v&1 else 1)*e(u,v)
                        for u,v in combinations(T,2)] + extra
            for p in paths6(A):
                k = ('path',p)
                if k not in seen:
                    seen.add(k)
                    add(ban_pattern(p,[]))
                    added += 1
                    cuts['P6'] += 1
                    if added == 60:
                        break
            for i in D:
                C = tuple(j for j in D if j!=i)
                rr = i+4
                for dest in product(*(bits(N[c]) for c in C)):
                    T = tuple(sorted(set(dest)))
                    if N[rr] & ~reduce(or_,(N[t] for t in T)):
                        continue
                    k = ('move',i,dest)
                    if k not in seen:
                        seen.add(k)
                        add([-e(c,t) for c,t in zip(C,dest) if c!=t]+reply_choices(i,T))
                        cuts['missing safe reply'] += 1
                        added += 1
            if added:
                continue
            # A paw or rim that dominates THIS model is not a forbidden seed:
            # permit all extensions by an existing, as-yet unconstrained nonneighbor.
            for k in (4,6):
                for T in combinations(range(n),k):
                    if reduce(or_,(N[t] for t in T)) != V:
                        continue
                    m = sum(1<<t for t in T)
                    deg = sorted((A[t]&m).bit_count() for t in T)
                    if k==4:
                        if deg != [1,2,2,3]:
                            continue
                    else:
                        if deg != [2]*6:
                            continue
                        x = 1<<T[0]
                        for _ in range(3):
                            x |= reduce(or_,(A[t] for t in bits(x))) & m
                        if x!=m:
                            continue
                    add(ban_pattern(T,[q for v,q in choices(T)]))
                    cuts['dominating paw' if k==4 else 'dominating C6'] += 1
                    added += 1
            if not added:
                return 'SAT',dict(cuts),A
        return 'UNKNOWN (time budget)',dict(cuts),None
    finally:
        S.delete()

def fixed(A):
    n = len(A)
    V = (1<<n)-1
    nb = np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint64)
    safe = np.uint64(V) ^ (nb[:,None,None]|nb[None,:,None]|nb[None,None,:])
    tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    adj = [list(bits(int(s))) for s in nb]
    x = safe
    hist = []
    while True:
        t = x[tri]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        w = np.zeros_like(safe)
        for i in range(n):
            np.bitwise_or(w,nb[i],out=w,where=(x & np.uint64(1<<i))!=0)
        for axis in range(3):
            y = np.moveaxis(w,axis,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[t],axis=0)
                                      for t in adj]),0,axis)
        w &= safe
        if np.array_equal(w,x):
            return hist
        x = w

for n in range(8,17):
    status,cuts,A = base_search(n, 10 if n<=11 else 27)
    print("base n, status, certified cuts:",n,status,cuts,flush=True)
    if A is None:
        continue
    print("base earlier-neighbor masks:",[a&((1<<i)-1) for i,a in enumerate(A)])
    B = [sum(1<<j for j in range(4*n) if
             A[i//4]>>(j//4)&1 or (i//4==j//4 and (i-j)%4 in (1,3)))
         for i in range(4*n)]
    # For P6 enumeration, count all legal final vertices by popcount.
    def oriented_count(A):
        N = [a|1<<i for i,a in enumerate(A)]
        def grow(v,left,av):
            t = A[v]&av
            if left==1:
                return t.bit_count()
            return sum(grow(j,left-1,av&~N[v]) for j in bits(t))
        V = (1<<len(A))-1
        return sum(grow(i,5,V^(1<<i)) for i in range(len(A)))
    for name,G in [('base',A),('shared-C4 completion',B)]:
        print(name,"oriented P6:",oriented_count(G),
              "unrestricted three-cop fixed point:",fixed(G),flush=True)
    for i in range(4):
        C = tuple(4*j for j in range(4) if j!=i)
        r = 4*(4+i)
        N = [a|1<<j for j,a in enumerate(B)]
        moves = {tuple(sorted(t)) for t in product(*(bits(N[c]) for c in C))}
        least = len(B)
        for T in moves:
            blocked = reduce(or_,(N[t] for t in T))
            q = sum((not (blocked & (15<<(4*j)))) *
                    (N[r] & (15<<(4*j))).bit_count() for j in range(n))
            least = min(least,q)
        assert least>0
        print("omitted star vertex, start, legal moves, minimum jointly witnessed replies:",
              i,r,len(moves),least)
    break
```
