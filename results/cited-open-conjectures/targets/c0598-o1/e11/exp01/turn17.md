```python
from itertools import combinations, product, permutations
from functools import reduce
from operator import or_
from collections import Counter, defaultdict
from time import monotonic

# Unbounded-order test, not a catalog of bases: B is triangle-free and
# P6-free, D is a dominating square or claw, and G substitutes a C4 at
# every vertex of B. D in G meets triangles. For a common postmove reply,
# its bag q must strictly avoid all three cop bags. For each frozen pair
# a,b, q must have a neighbor x outside N_B[a] U N_B[b]. Otherwise the
# robber is confined to its own bag and the mobile cop can dominate it.
# Conversely q,x suffice: against one mobile cop, use the two joined
# C4 bags. No third bag sees both (triangle-freeness), and if the mobile
# cop is inside a bag the robber can occupy and shadow its antipode.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(it):
    return sum(1<<j for j in it)
def union(it):
    return reduce(or_,it,0)
def grow(A,m):
    n = len(A)
    return tuple(s|(((m>>i)&1)<<n) for i,s in enumerate(A))+(m,)

I = {k:list(combinations(range(k),2)) for k in (4,5)}
bad5 = defaultdict(set)
bad4 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    shape = lambda k: mask(j for j,t in enumerate(I[k]) if t in E)
    sub = lambda v,k: mask(i for i in range(k) if (i,v) in E)
    bad5[shape(5)].add(sub(5,5))
    if (4,5) in E:
        bad4[shape(4)][sub(4,4)].add(sub(5,4))
def pat(A,T):
    return mask(k for k,(i,j) in enumerate(I[len(T)]) if A[T[i]]>>T[j]&1)
def lift(T,s):
    return mask(T[i] for i in bits(s))

def types(A,prev):
    n = len(A)
    if prev is None:
        P = [s for s in range(1<<n) if s&15 and
             not any(A[i]&s for i in bits(s))]
        subs = combinations(range(n),5)
    else:
        P = prev+[s|(1<<(n-1)) for s in prev if not s&A[-1]]
        subs = (t+(n-1,) for t in combinations(range(n-1),4))
    for T in subs:
        no = bad5.get(pat(A,T))
        if no:
            m = mask(T)
            ban = {lift(T,t) for t in no}
            P = [s for s in P if (s&m) not in ban]
    return P

def branch(A,P):
    n = len(A)
    old = (1<<n)-1
    V = (1<<(n+len(P)))-1
    F = list(A)+P.copy()
    for j,t in enumerate(P,n):
        for i in bits(t):
            F[i] |= 1<<j
    # Legal edges between new witnesses: no triangle, no P6; no demand
    # that witnesses for different pairs or moves be different vertices.
    ext = V^old
    for j,p in enumerate(P,n):
        F[j] |= ext & ~union(F[i] for i in bits(p))
    for T in combinations(range(n),4):
        rel = bad4.get(pat(A,T))
        if rel:
            m = mask(T)
            cl = defaultdict(int)
            for j,p in enumerate(P,n):
                cl[p&m] |= 1<<j
            for s,bs in rel.items():
                L = cl.get(lift(T,s),0)
                if L:
                    right = union(cl.get(lift(T,b),0) for b in bs)
                    for j in bits(L):
                        F[j] &= ~right
    N = [f|1<<j for j,f in enumerate(F)]
    moves = sorted({tuple(sorted(t)) for t in product(*(bits(N[c]&old) for c in (1,2,3)))})
    best = None
    for T in moves:
        qs = N[4] & ~union(N[t] for t in T)
        guard = [V & ~(N[a]|N[b]) for a,b in combinations(T,2)]
        choices = 0
        ready = False
        for q in bits(qs):
            needs = [F[q]&s for s in guard]
            if not all(needs):
                continue
            if q>=n:
                choices |= 1<<q
                continue
            missing = [w for w in needs if not w&old]
            if not missing:
                ready = True
                break
            choices |= min(missing,key=int.bit_count)
        if not ready and (best is None or choices.bit_count()<best[0].bit_count()):
            best = choices,T
            if not choices:
                break
    return best

def run(name,edges,secs):
    A = [0]*5
    for u,v in edges+[(0,4)]:
        A[u] |= 1<<v
        A[v] |= 1<<u
    stack = [(tuple(A),None)]
    end = monotonic()+secs
    hist = Counter()
    leaves = Counter()
    biggest = 0
    while stack and monotonic()<end:
        A,prev = stack.pop()
        n = len(A)
        biggest = max(biggest,n)
        if n>22:
            hist['unresolved at cap'] += 1
            continue
        P = types(A,prev)
        b = branch(A,P)
        if b is None:
            print("FINITE SURVIVOR",name,"base earlier-neighbor masks",
                  [a&((1<<i)-1) for i,a in enumerate(A)],flush=True)
            hist['survivor'] += 1
            break
        s,T = b
        if not s:
            leaves[n] += 1
            continue
        opts = sorted((P[j-n] for j in bits(s)),key=lambda t:(t.bit_count(),t))
        if n==5:
            print(name,"first required witness for move",T,"attachment alternatives",opts,flush=True)
        banned = set()
        kids = []
        for t in opts:
            kids.append((grow(A,t),[p for p in P if p not in banned]))
            banned.add(t)
        stack.extend(reversed(kids))
        hist['splits'] += 1
    print(name,"counts",dict(hist),"closed leaves by order",sorted(leaves.items()),
          "pending",len(stack),"largest",biggest,flush=True)

for name,edges in [
    ('square',[(0,1),(1,3),(2,3),(0,2)]),
    ('claw omit center',[(0,1),(0,2),(0,3)]),
    ('claw omit leaf',[(0,1),(1,2),(1,3)])]:
    run(name,edges,74)
```
