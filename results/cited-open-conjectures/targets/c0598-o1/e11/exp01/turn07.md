```python
from itertools import combinations, permutations, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def union(xs):
    return reduce(or_,xs,0)

# Abstract robber positions: individual seed vertices plus all admissible
# one-vertex types. Two distinct types can be adjacent only if their joint
# extension with that edge has no induced P6. Repeated types can always pass.
I = {k:list(combinations(range(k),2)) for k in (4,5)}
bad5 = defaultdict(set)
bad4 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    shape = lambda k: sum(1<<j for j,t in enumerate(I[k]) if t in E)
    mask = lambda i,k: sum(1<<j for j in range(k) if (j,i) in E)
    bad5[shape(5)].add(mask(5,5))
    if (4,5) in E:
        bad4[shape(4)][mask(4,4)].add(mask(5,4))

def shape(A,T):
    return sum(((A[T[i]]>>T[j])&1)<<k for k,(i,j) in enumerate(I[len(T)]))

def lift(T,m):
    return sum(1<<T[i] for i in bits(m))

def types(A,prev):
    n = len(A)
    if prev is None:
        P = np.arange(1<<n,dtype=np.int64)
        P = P[(P&15)!=0]
        subs = combinations(range(n),5)
    else:
        P = np.array(prev,dtype=np.int64)
        P = np.concatenate((P,P|(1<<(n-1))))
        subs = (t+(n-1,) for t in combinations(range(n-1),4))
    for T in subs:
        s = shape(A,T)
        if s in bad5:
            m = sum(1<<i for i in T)
            for x in bad5[s]:
                P = P[(P&m)!=lift(T,x)]
    return sorted(map(int,P))

def graph(A,P):
    n,k = len(A),len(P)
    old = (1<<n)-1
    V = (1<<(n+k))-1
    N = [s|1<<i for i,s in enumerate(A)]
    F = [V & ~old]*k
    for T in combinations(range(n),4):
        pat = bad4.get(shape(A,T))
        if not pat:
            continue
        M = sum(1<<i for i in T)
        ix = defaultdict(list)
        for j,t in enumerate(P):
            ix[t&M].append(j)
        cls = {t:sum(1<<(n+j) for j in J) for t,J in ix.items()}
        for p,L in pat.items():
            J = ix.get(lift(T,p))
            if J:
                x = ~union(cls.get(lift(T,q),0) for q in L)
                for j in J:
                    F[j] &= x
    for j,t in enumerate(P):
        for i in bits(t):
            N[i] |= 1<<(n+j)
        F[j] |= t | (1<<(n+j))
    return N+F

def oracle(A,P,F,active):
    n = len(A)
    neigh = [tuple(bits(a|1<<i)) for i,a in enumerate(A)]
    @lru_cache(maxsize=2048)
    def spread(s):
        x = 0
        for i in bits(s):
            x |= F[i]
            if x&active==active:
                break
        return x
    @lru_cache(None)
    def pair(a,b):
        rem = active & ~(F[a]|F[b])
        safe = [rem & ~F[c] for c in range(n)]
        x = safe
        while True:
            w = [spread(s) for s in x]
            y = [s & reduce(and_,(w[j] for j in neigh[c]),active) if s else 0
                 for c,s in enumerate(safe)]
            if y==x:
                return x
            x = y
    def replies(T,r):
        a,b,c = T
        return F[r] & pair(a,b)[c] & pair(a,c)[b] & pair(b,c)[a]
    return replies

def branch(A,P):
    n = len(A)
    old = (1<<n)-1
    V = (1<<(n+len(P)))-1
    F = graph(A,P)
    full = oracle(A,P,F,V)
    known = oracle(A,P,F,old)
    best = None
    def offer(s,label):
        nonlocal best
        if best is None or s.bit_count()<best[0].bit_count():
            best = s,label
        return not s
    # In a counterexample none of these forbidden dominating sets can
    # dominate its completion. Allow all unseen types avoiding the set.
    for k in (3,4,6):
        for T in combinations(range(n),k):
            covered = union(F[t] for t in T)
            if covered&old!=old:
                continue
            if k!=3:
                m = sum(1<<i for i in T)
                deg = sorted((A[i]&m).bit_count() for i in T)
                if deg!=([1,2,2,3] if k==4 else [2]*6):
                    continue
                if k==6:
                    w = 1<<T[0]
                    for _ in range(3):
                        w |= union(A[i] for i in bits(w))&m
                    if w!=m:
                        continue
            if offer(V&~covered,'dominating '+str(k)):
                return best
    refine = []
    for i in range(4):
        r = 4+i
        C = tuple(j for j in range(4) if j!=i)
        moves = sorted({tuple(sorted(t)) for t in product(*(bits(F[c]&old) for c in C))})
        for T in moves:
            h = full(T,r)
            if not h&old:
                if offer(h,'guard response '+str((i,T))):
                    return best
            elif not known(T,r):
                refine.append(((h.bit_count(),T,i),r,T))

    # If old replies survive only by assuming other types exist, extract
    # a necessary disjunction: remove types until this move is losing
    # even in the optimistic abstract guard-pair game.
    for _,r,T in sorted(refine)[:3]:
        def possible(active):
            return bool(oracle(A,P,F,active)(T,r))
        ban = list(range(n,n+len(P)))
        allowed = old
        def shrink(g):
            nonlocal allowed
            if not g:
                return []
            s = sum(1<<j for j in g)
            if not possible(allowed|s):
                allowed |= s
                return []
            if len(g)==1:
                return g
            h = len(g)//2
            return shrink(g[:h])+shrink(g[h:])
        critical = shrink(ban)
        assert not possible(V ^ sum(1<<j for j in critical))
        if offer(sum(1<<j for j in critical),'guard strategy '+str((r-4,T))):
            return best
    return best

def seed(e):
    A = [0]*8
    for i,j in ([(0,i) for i in (1,2,3)] + [(i,4+i) for i in range(4)]
                + [(4,i) for i in (5,6,7)] + list(combinations((5,6,7),2))[:e]):
        A[i] |= 1<<j
        A[j] |= 1<<i
    return tuple(A)

def grow(A,m):
    n = len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def certificate(A):
    n = len(A)
    V = (1<<n)-1
    N = [a|1<<i for i,a in enumerate(A)]
    counts = [0]*6
    def path(v,d,av):
        counts[d-1] += 1
        if d<6:
            for j in bits(A[v]&av):
                path(j,d+1,av&~N[v])
    for i in range(n):
        path(i,1,V^(1<<i))
    z = np.array(N,dtype=np.uint64)
    safe = np.uint64(V)^(z[:,None,None]|z[None,:,None]|z[None,None,:])
    tri = tuple(np.array([(i,j,k) for k in range(n) for j in range(k+1)
                          for i in range(j+1)]).T)
    hist = []
    x = safe
    while True:
        t = x[tri]
        hist.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        w = np.zeros_like(x)
        for i in range(n):
            np.bitwise_or(w,z[i],out=w,where=(x&np.uint64(1<<i))!=0)
        for ax in range(3):
            y = np.moveaxis(w,ax,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[list(bits(s))],axis=0)
                                      for s in N]),0,ax)
        w &= safe
        if np.array_equal(w,x):
            return counts,hist
        x = w

for e,secs in ((3,15),(2,55),(0,155)):
    A = seed(e)
    end = monotonic()+secs
    stack = [(A,None)]
    tally = Counter()
    leaves = Counter()
    largest = 0
    while stack and monotonic()<end:
        A,prev = stack.pop()
        n = len(A)
        largest = max(largest,n)
        P = types(A,prev)
        if n>17 or len(P)>1300:
            tally['size-capped unresolved'] += 1
            continue
        b = branch(A,P)
        if b is None:
            print("EXACT fixed-guard survivor",e,[a&((1<<i)-1) for i,a in enumerate(A)],
                  "path counts, unrestricted fixed point",certificate(A),flush=True)
            break
        s,label = b
        opts = sorted((P[j-n] for j in bits(s)),key=lambda t:(t.bit_count(),t))
        if n==8:
            print("initial seed",e,"types",len(P),"necessary clause",label,opts,flush=True)
        if not opts:
            leaves[label.split(' ')[0]] += 1
            if n==8:
                print("order-independent root contradiction",e,label,flush=True)
            continue
        tally['splits'] += 1
        # Disjoint branches: a completion uses a first type in this ordered clause.
        dis = set()
        children = []
        for m in opts:
            children.append((grow(A,m),[p for p in P if p not in dis]))
            dis.add(m)
        stack.extend(reversed(children))
    print("leaf-private edge count",e,"pending",len(stack),"largest",largest,
          "branches",dict(tally),"certified leaves",dict(leaves),flush=True)
```
