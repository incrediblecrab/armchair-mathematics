```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter, defaultdict
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def union(it):
    return reduce(or_, it, 0)
def lift(T,m):
    return sum(1<<T[i] for i in bits(m))
def grow(A,m):
    n = len(A)
    return tuple(s|(((m>>i)&1)<<n) for i,s in enumerate(A))+(m,)

# Four-set bicliques not covered by the dominating-paw result: claw,
# square, diamond, clique. For the latter three try every inequivalent
# choice of initially omitted vertex, keeping the other three cops on D.
shapes = {
    'square': [(0,1),(1,2),(2,3),(0,3)],
    'diamond-high': [(0,1),(0,2),(0,3),(1,2),(1,3)],
    'diamond-low': [(0,1),(0,2),(1,2),(1,3),(2,3)],
    'clique': list(combinations(range(4),2)),
    'claw': [(0,1),(0,2),(0,3)]}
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
def pat(A,T):
    return sum(((A[T[i]]>>T[j])&1)<<k for k,(i,j) in enumerate(I[len(T)]))
def p6(A):
    V = (1<<len(A))-1
    def rec(v,av,p):
        if len(p)==6:
            return p
        for j in bits(av&A[v]):
            h = rec(j,av&~(A[v]|1<<v),p+(j,))
            if h:
                return h
    return next((h for i in range(len(A)) if (h:=rec(i,V^(1<<i),(i,)))),None)
def initial(name):
    D = set(shapes[name])
    perm = [(0,)+s for s in permutations((1,2,3))]
    aut = [p for p in perm if {tuple(sorted((p[i],p[j]))) for i,j in D}==D]
    pairs = list(combinations((1,2,3),2))
    for k in range(8):
        E = [t for j,t in enumerate(pairs) if k>>j&1]
        if any(sum(1<<pairs.index(tuple(sorted((p[i],p[j])))) for i,j in E)<k
               for p in aut):
            continue
        edges = list(D)+[(i,i+4) for i in range(4)]+[(4,j) for j in (5,6,7)]
        edges += [(i+4,j+4) for i,j in E]
        A = [0]*8
        for i,j in edges:
            A[i] |= 1<<j
            A[j] |= 1<<i
        yield k,tuple(A)

def types(A,prev):
    n = len(A)
    if prev is None:
        P = [s for s in range(1<<n) if s&15]
        subs = combinations(range(n),5)
    else:
        P = prev+[s|(1<<(n-1)) for s in prev]
        subs = (t+(n-1,) for t in combinations(range(n-1),4))
    for T in subs:
        no = bad5.get(pat(A,T))
        if no:
            m = sum(1<<j for j in T)
            q = {lift(T,t) for t in no}
            P = [s for s in P if (s&m) not in q]
    return P

def abstract(A,P):
    n = len(A)
    V = (1<<(n+len(P)))-1
    old = (1<<n)-1
    F = [s | 1<<i for i,s in enumerate(A)]
    F += [V ^ old for t in P]
    for j,t in enumerate(P,n):
        for i in bits(t):
            F[i] |= 1<<j
        F[j] |= t
    for T in combinations(range(n),4):
        no = bad4.get(pat(A,T))
        if not no:
            continue
        m = sum(1<<i for i in T)
        ix = defaultdict(list)
        for j,p in enumerate(P,n):
            ix[p&m].append(j)
        cls = {p:sum(1<<j for j in l) for p,l in ix.items()}
        for p,l in no.items():
            forb = union(cls.get(lift(T,q),0) for q in l)
            if forb:
                for j in ix.get(lift(T,p),()):
                    F[j] &= ~forb
    return F

def check(A,P):
    n = len(A)
    V = (1<<(n+len(P)))-1
    old = (1<<n)-1
    F = abstract(A,P)
    adj = [tuple(bits(F[i]&old)) for i in range(n)]
    Cs = [tuple(j for j in range(4) if j!=i) for i in range(4)]
    moves = [sorted({tuple(sorted(t)) for t in product(*(adj[c] for c in C))})
             for C in Cs]
    best = None
    def offer(s,label):
        nonlocal best
        if best is None or s.bit_count()<best[0].bit_count():
            best = s,label
        return s==0
    for k in (3,4,6):
        for T in combinations(range(n),k):
            cover = union(F[t] for t in T)
            if cover&old != old:
                continue
            if k>3:
                m = sum(1<<i for i in T)
                deg = sorted((A[i]&m).bit_count() for i in T)
                if deg != ([1,2,2,3] if k==4 else [2]*6):
                    continue
                if k==6:
                    seen = 1<<T[0]
                    for _ in range(3):
                        seen |= union(A[j] for j in bits(seen))&m
                    if seen!=m:
                        continue
            if offer(V&~cover,'dom'+str(k)):
                return best

    @lru_cache(maxsize=4096)
    def spread(s):
        return union(F[j] for j in bits(s))

    def oracle(active):
        @lru_cache(None)
        def pair(a,b):
            rem = active & ~(F[a]|F[b])
            safe = tuple(rem & ~F[c] for c in range(n))
            x = safe
            while True:
                w = tuple(spread(s) for s in x)
                y = tuple(reduce(and_,(w[j] for j in adj[c]),s) if s else 0
                          for c,s in enumerate(safe))
                if y==x:
                    return x
                x = y
        @lru_cache(None)
        def joint(T):
            a,b,c = T
            return pair(a,b)[c]&pair(a,c)[b]&pair(b,c)[a]
        return joint

    J = oracle(V)
    # Opposite each omitted D-vertex: a viable start must admit a jointly
    # fixed-guard-evasive reply after EVERY unrestricted seed-cop move.
    X = []
    weak = []
    for i,C in enumerate(Cs):
        r = 4+i
        s = V & ~union(F[c] for c in C)
        for T in moves[i]:
            h = J(T)&F[r]
            if not h&old and offer(h,'guard'):
                return best
            s &= spread(J(T))
            if h&old:
                weak.append((h.bit_count(),T,r))
        X.append(s)
    # Any omission can switch to any other by sliding along a path in D.
    # Preserve the quantifiers: each new omission has its own reply, which
    # must pass its own one-move test. New vertices can still realize it.
    while True:
        common = reduce(and_,(spread(s) for s in X),V)
        Y = [s&common for s in X]
        if Y==X:
            break
        X = Y
    for i in range(4):
        if not (X[i]>>(4+i)&1):
            return 0,'switch+guard'
        for j in range(4):
            h = F[4+i]&X[j]
            if not h&old and offer(h,'switch witness'):
                return best
    if best is not None and best[0].bit_count()<=2:
        return best
    real = oracle(old)
    for _,T,r in sorted(weak):
        if real(T)&F[r]:
            continue
        # The seed-only failure is not a contradiction. Identify a set of
        # optional types whose simultaneous absence certifies the same failure.
        allowed = old
        def shrink(g):
            nonlocal allowed
            if not g:
                return 0
            if not (oracle(allowed|g)(T)&F[r]):
                allowed |= g
                return 0
            if not g&(g-1):
                return g
            idx = list(bits(g))
            h = sum(1<<j for j in idx[:len(idx)//2])
            return shrink(h)|shrink(g^h)
        crit = shrink(V^old)
        assert not (oracle(V^crit)(T)&F[r])
        offer(crit,'mobile guard witness')
        break
    return best

# Balance time between inequivalent seeds. Frontier and caps are never exclusions.
deadline = monotonic()+242
for name in shapes:
    roots = list(initial(name))
    print("shape",name,"inequivalent private patterns",len(roots),flush=True)
    for mask,R in roots:
        h = p6(R)
        if h:
            print(mask,"induced P6",h,flush=True)
            continue
        stack = [(R,None)]
        end = min(deadline,monotonic()+9)
        out = Counter()
        tops = 0
        while stack and monotonic()<end:
            A,prev = stack.pop()
            P = types(A,prev)
            tops = max(tops,len(A))
            if len(P)>750 or len(A)>15:
                out['unresolved cap'] += 1
                continue
            b = check(A,P)
            if b is None:
                out['no further clause'] += 1
                print("test finite seed",name,mask,[s&((1<<i)-1) for i,s in enumerate(A)],
                      flush=True)
                break
            s,label = b
            if not s:
                out['closed '+label] += 1
                continue
            opts = sorted((P[i-len(A)] for i in bits(s)),key=lambda t:(t.bit_count(),t))
            if len(A)==8:
                print("root",mask,"required",label,opts,flush=True)
            take = set()
            kids = []
            for t in opts:
                kids.append((grow(A,t),[p for p in P if p not in take]))
                take.add(t)
            stack.extend(reversed(kids))
            out['splits'] += 1
        print("mask",mask,"pending",len(stack),"largest",tops,dict(out),flush=True)
```
