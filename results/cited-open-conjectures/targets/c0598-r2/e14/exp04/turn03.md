```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache

def norm(v):
    a = next(x % 3 for x in v if x % 3)
    return tuple(a*x % 3 for x in v)

P = [v for v in product(range(3), repeat=4) if any(v) and norm(v) == v]
idx = {v:i for i,v in enumerate(P)}
n = len(P)
F = (1 << n)-1

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def B(x,y):
    return (x[0]*y[2]+x[1]*y[3]+x[2]*y[0]+x[3]*y[1]) % 3

base = [sum(1<<j for j,y in enumerate(P) if B(x,y)) for x in P]
G = []
for k in range(4):
    g = []
    for x,y,z,w in P:
        a,b,c,d = x,y,-w,z
        a,b,c,d = [(c,d,a,b),(a,b,c+a,d+b),(-a,-b,c,d),(a,c,b,d)][k]
        g.append(idx[norm((a,b,d,-c))])
    assert len(set(g)) == n
    assert all((base[i]>>j & 1) == (base[g[i]]>>g[j] & 1)
               for i in range(n) for j in range(n))
    G.append(g)

def canon(a,b,c,d):
    return sum(sorted((tuple(sorted((a,b))),tuple(sorted((c,d))))), ())

seen = set()
reps = []
for a,b,c,d in combinations(range(n),4):
    for t in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
        if t in seen:
            continue
        queue = [t]
        seen.add(t)
        for i,j,k,l in queue:
            for g in G:
                u = canon(g[i],g[j],g[k],g[l])
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        reps.append((t,len(queue)))
assert len(reps) == 408 and sum(w for _,w in reps) == 274170
del seen

def adjacency(t):
    s = list(range(n))
    a,b,c,d = t
    s[a],s[b],s[c],s[d] = b,a,d,c
    return [sum(1<<j for j in range(n) if i!=j and
                (base[s[i]]>>j & 1) and (base[s[j]]>>i & 1)) for i in range(n)]

def p6_count(A,U):
    def ext(start,end,unused,depth):
        Q = unused & A[end]
        if depth == 5:
            return (Q >> (start+1)).bit_count()
        return sum(ext(start,i,unused & ~A[end],depth+1) for i in bits(Q))
    return sum(ext(i,i,U ^ (1<<i),1) for i in bits(U))

def fixed_guard_search(t, sample=False):
    A = adjacency(t)
    N = [a | 1<<i for i,a in enumerate(A)]
    M = sum(1<<i for i in t)

    @lru_cache(None)
    def chordal(S):
        if S.bit_count() < 4:
            return True
        for i in bits(S):
            D = S & A[i]
            if all(not (D & ~N[j]) for j in bits(D)):
                return chordal(S ^ (1<<i))
        return False

    def covers(U):
        C = [0]*n
        for i,j in combinations(bits(U),2):
            if not chordal(U & ~(N[i] | N[j])):
                C[i] |= 1<<j
                C[j] |= 1<<i
        D = U ^ M
        for i in bits(M):
            if M & ~(C[i] | 1<<i):
                return []
            D &= C[i]

        def maximal(S,T,X):
            if not T:
                if not X:
                    yield S
                return
            p = max(bits(T|X),key=lambda j:(C[j]&T).bit_count())
            for j in bits(T & ~C[p]):
                b = 1<<j
                yield from maximal(S|b,T&C[j],X&C[j])
                T ^= b
                X |= b
        return list(maximal(M,D,0))

    # Every genuinely resistant subset inside U lies inside one of its
    # maximal compatible cliques. Recompute the chordal residuals INSIDE
    # each clique; an original nonchordal residual need not stay nonchordal.
    stack = [(F,0)]
    visited = set()
    fixed = set()
    depth = 0
    example = None
    while stack:
        U,h = stack.pop()
        if U in visited:
            continue
        visited.add(U)
        depth = max(depth,h)
        for V in covers(U):
            if sample and h == 0 and V.bit_count()==17 and p6_count(A,V)==0:
                example = V
            if V == U:
                fixed.add(V)
            else:
                stack.append((V,h+1))
    return depth,len(visited),fixed,example

hist = Counter()
weighted = Counter()
fixed_orbits = []
example = None
for t,w in reps:
    h,c,ff,e = fixed_guard_search(t, t==(0,4,27,35))
    hist[h,bool(ff)] += 1
    weighted[h,bool(ff)] += w
    if ff:
        fixed_orbits.append((t,w,len(ff),max(s.bit_count() for s in ff)))
    if e is not None:
        example = (t,e)
print("(deepest refinement, nonempty fixed family): (orbits,labeled swaps)",
      {k:(hist[k],weighted[k]) for k in sorted(hist)})
print("fixed-family representatives (first 12):",fixed_orbits[:12],flush=True)

def game(A,k):
    m = len(A)
    full = (1<<m)-1
    N = [a | 1<<i for i,a in enumerate(A)]
    cc = list(combinations_with_replacement(range(m),k))
    ids = {c:i for i,c in enumerate(cc)}
    def union(seq):
        v = 0
        for x in seq:
            v |= x
        return v
    W = [full & ~union(N[i] for i in c) for c in cc]
    moves = [set(ids[tuple(sorted(d))] for d in product(*(bits(N[i]) for i in c)))
             for c in cc]
    rounds = [sum(x.bit_count() for x in W)]
    while True:
        reply = [union(N[r] for r in bits(s)) for s in W]
        out = W.copy()
        for i,s in enumerate(W):
            for j in moves[i]:
                s &= reply[j]
                if not s:
                    break
            out[i] = s
        if out == W:
            break
        W = out
        rounds.append(sum(x.bit_count() for x in W))
    return len(cc),sum(bool(s) for s in W),rounds

if example is not None:
    t,U = example
    V = list(bits(U))
    A = adjacency(t)
    A0 = [sum(1<<j for j,v in enumerate(V) if A[u]>>v & 1) for u in V]
    R = 1
    while True:
        T = R
        for r in bits(R):
            T |= A0[r]
        if T == R:
            break
        R = T
    assert R.bit_count() == len(V)
    print("extremal first-refinement example: swaps",t,"retained",V)
    print("normalized retained coordinates:",[P[i] for i in V])
    print("unoriented induced P6 count:",p6_count(A,U))
    for k in (1,2,3):
        q,nonempty,rounds = game(A0,k)
        print("k, cop multisets, multisets with nonempty W, safe-state counts:",k,q,nonempty,rounds)
        if nonempty < q:
            break
```
