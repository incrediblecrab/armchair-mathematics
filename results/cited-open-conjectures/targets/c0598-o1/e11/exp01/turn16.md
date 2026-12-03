```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
import numpy as np

# Allow partial, not necessarily complete, attachments between translates
# of the marked square. The vertex set is F_2^5, shores {0,3} and {1,2}.
# The cop-omission and private robber are normalized to 0 and 4. Each
# surviving graph is completed by substituting C4 at every vertex; then
# strict base safety supplies all three simultaneous rooted cycle witnesses.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(it):
    return sum(1<<j for j in it)
def union(it):
    return reduce(or_,it,0)

B = 32
V = (1<<B)-1
C = (1,2,3)
r = 4
S = Glucose4()
uid = 31
def fresh():
    global uid
    uid += 1
    return uid
for d in (1,2,4):
    S.add_clause([d])
for d in (5,6,7):
    S.add_clause([-d])
for u in range(8,32,4):
    S.add_clause(list(range(u,u+4)))

@lru_cache(None)
def outside(T,root):
    # A true selector certifies all needed (non)edges, including a pass.
    L = []
    for q in range(B):
        if q in T:
            continue
        neg = {q^t for t in T}
        pos = set() if root is None or root==q else {q^root}
        if neg&pos:
            continue
        y = fresh()
        for d in neg:
            S.add_clause([-y,-d])
        for d in pos:
            S.add_clause([-y,d])
        L.append(y)
    return L

# A violation of three-cop win has no dominating triple. For this
# construction we explicitly ask for no dominating triple in the base.
for a,b in combinations(range(1,B),2):
    if (0,a,b)==min(tuple(sorted(x^u for x in (0,a,b))) for u in (0,a,b)):
        S.add_clause(outside((0,a,b),None))

def p6cuts(A,D):
    def rec(p,av):
        v = p[-1]
        if len(p)==5:
            for j in bits(av&A[v]):
                t = p+(j,)
                ds = {a^b for a,b in combinations(t,2)}
                yield tuple(sorted(-d if d in D else d for d in ds))
        else:
            for j in bits(av&A[v]):
                yield from rec(p+(j,),av&~(A[v]|1<<v))
    yield from rec((0,),V^1)

def residual_tests(A,N,moves):
    # Exact projected two-guard game on the C4 substitution. The antipode
    # of a stationary guard is isolated outside its neighborhood and loses.
    # Against the mobile cop alone a robber in its bag may shadow its
    # antipode; entering a new bag from a neighbor allows any lift there.
    @lru_cache(None)
    def spread(s):
        return union(N[j] for j in bits(s))
    @lru_cache(None)
    def pair(a,b):
        rem = V & ~(N[a]|N[b])
        safe = [rem&~s for s in A]
        x = safe
        while True:
            w = [spread(s) for s in x]
            y = [reduce(and_,(w[j] for j in bits(N[c])),s) for c,s in enumerate(safe)]
            if y==x:
                return x
            x = y
    least = B
    for a,b,c in moves:
        q = N[r]&pair(a,b)[c]&pair(a,c)[b]&pair(b,c)[a]
        least = min(least,q.bit_count())
        if not q:
            return 0,(a,b,c)
    return least,None

# The stabilizer fixing 0 and 4, preserving the square and its missing
# vertex, can swap directions 1,2. Images of directions 8,16 complete
# an arbitrary basis extending the first three images.
acts = []
for a,b in ((1,2),(2,1)):
    for u in range(8,32):
        for v in range(8,32):
            if (u^v)<8:
                continue
            p = (a,b,4,u,v)
            acts.append([reduce(int.__xor__,(p[j] for j in bits(x)),0) for x in range(B)])

def direct(gen):
    # Direct, unprojected path count and unrestricted fixed point on the
    # 128 actual vertices, with all simultaneous cop moves and passes.
    n = 128
    gs = [4*d+i for d in gen for i in range(4)]+[1,2]
    A = [mask(i^d for d in gs) for i in range(n)]
    N = [s|1<<j for j,s in enumerate(A)]
    V1 = (1<<n)-1
    counts = [0]*6
    def walk(v,d,av):
        counts[d-1] += n
        t = av&A[v]
        if d==5:
            counts[5] += n*t.bit_count()
        else:
            for j in bits(t):
                walk(j,d+1,av&~N[v])
    walk(0,1,V1^1)
    assert counts[-1]==0
    I = np.arange(n)
    z = np.zeros(n,dtype=bool)
    z[[0]+gs] = True
    dif = I[:,None]^I[None,:]
    safe = ~(z[None,None,:]|z[dif][:,None,:]|z[dif][None,:,:])
    x = safe
    hist = []
    while True:
        t = x.sum(axis=-1,dtype=np.int64)
        eq = (I[:,None]==0)|(I[None,:]==0)|(I[:,None]==I[None,:])
        def tot(t):
            same = int(t[0,0])
            return n*same+n*(int(t[eq].sum())-same)//3+n*int(t[~eq].sum())//6
        hist.append((tot(t),tot(t!=0)))
        w = x.copy()
        for d in gs:
            w |= np.take(x,I^d,axis=2,mode='clip')
        for ax in (0,1):
            y = w.copy()
            for d in gs:
                y &= np.take(w,I^d,axis=ax,mode='clip')
            w = y
        y = w.copy()
        for d in gs:
            y &= w[np.ix_(I^d,I^d,I^d)]
        y &= safe
        if np.array_equal(y,x):
            return counts,hist
        x = y

seen = set()
demandcuts = set()
tally = Counter()
out = Counter()
example = {}
end = monotonic()+220
status = 'time-limited'
while monotonic()<end:
    S.conf_budget(3000)
    sat = S.solve_limited()
    if sat is None:
        continue
    if not sat:
        status = 'exhaustive'
        break
    D = {x for x in S.get_model() if 1<=x<=31}
    A = [mask(i^d for d in D) for i in range(B)]
    N = [s|1<<i for i,s in enumerate(A)]
    add = 0
    for cl in p6cuts(A,D):
        if cl not in seen:
            S.add_clause(list(cl))
            seen.add(cl)
            add += 1
            if add==55:
                break
    if add:
        tally['models cut by induced P6'] += 1
        continue
    moves = {}
    for dest in product(*(bits(N[c]) for c in C)):
        T = tuple(sorted(dest))
        moves[T] = 1
        if N[r]&~union(N[t] for t in T):
            continue
        ds = tuple(sorted({c^t for c,t in zip(C,dest) if c!=t}))
        if (ds,T) not in demandcuts:
            demandcuts.add((ds,T))
            S.add_clause([-d for d in ds]+outside(T,r))
            add += 1
        if add>=60:
            break
    if add:
        tally['P6-free models cut by missing safe reply'] += 1
        continue
    least,bad = residual_tests(A,N,sorted(moves))
    orb = {mask(p[d] for d in D) for p in acts}
    for t in orb:
        S.add_clause([-j if t>>j&1 else j for j in range(1,B)])
    key = ('exact fixed-guard survivor' if least else 'cycles only',len(D))
    out[key] += len(orb)
    tally['viable marked symmetry orbits'] += 1
    if key not in example:
        example[key] = sorted(D)
        print("first representative",key,"XOR generators",sorted(D),"distinct base moves",
              len(moves),"min joint exact replies, first defeating projected move",least,bad,flush=True)
    if least:
        print("exact guard survivor lift: oriented path counts and unrestricted three-cop fixed point",
              direct(sorted(D)),flush=True)
        status = 'stopped at exact survivor'
        break
print("status",status,"search counts",dict(tally),"distinct P6 and safe-reply cuts",
      len(seen),len(demandcuts),"labeled cycle completions by exact result and degree",
      sorted(out.items()),flush=True)
S.delete()
```
