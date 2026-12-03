```python
# Test whether any two-cop-resistant H in the *entire* order-13 catalog
# can have a nonempty distinguishing footprint, without needing catalog files.
#
# For such a footprint T, each component of H-T is a module. Keep one
# representative per component. The quotient Q is an induced subgraph,
# T is a vertex cover, and a two-cop win on Q lifts to H: at projected
# capture inside a module, the capturing cop controls every exit while
# the other walks to a neighbor complete to the module.
#
# Merge equal neighborhoods outside the cover (independent twins) and
# delete outside leaves; both operations preserve a two-cop upper bound.
# If some vertex's CLOSED neighborhood contains all but at most one cover
# vertex, a guard there leaves a forest, and the second cop wins.
# Consequently for cover size t<=5 we need only test t=4,5: smaller
# covers either have this guard or cannot give a connected reduced graph
# with an edge. Inside the cover we need maximum degree <=t-3; outside
# it we need distinct neighborhoods of sizes 2 through t-2.
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A, m):
    b = 1 << len(A)
    return tuple(a | (b if m >> i & 1 else 0) for i,a in enumerate(A)) + (m,)

def p6(A):
    def ext(v, free, left):
        opts = free & A[v]
        if left == 1:
            return bool(opts)
        free &= ~A[v]
        return any(ext(w, free, left-1) for w in bits(opts))
    full = (1 << len(A))-1
    return any(ext(i, full ^ (1 << i), 5) for i in range(len(A)))

def connected(A):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        new = A[b.bit_length()-1] & ~seen
        todo |= new
        seen |= new
    return seen == (1 << len(A))-1

def dismantles(N, s):
    # Isolated vertices are already winning components. Otherwise delete
    # a closed-neighborhood-dominated vertex of the remaining graph.
    while s:
        for i in bits(s):
            m = N[i] & s
            others = m ^ (1 << i)
            if not others or any(not (m & ~N[j]) for j in bits(others)):
                s ^= 1 << i
                break
        else:
            return False
    return True

def resists(N):
    n = len(N)
    full = (1 << n)-1
    C = list(combinations_with_replacement(range(n),2))
    ids = {c:i for i,c in enumerate(C)}
    W = [full & ~(N[i] | N[j]) for i,j in C]
    rows = [[ids[min(x,y),max(x,y)] for x in bits(N[i]) for y in bits(N[j])]
            for i,j in C]
    @lru_cache(None)
    def near(m):
        return 0 if not m else N[(m & -m).bit_length()-1] | near(m & (m-1))
    while all(W):
        replies = [near(m) for m in W]
        new = []
        for m,row in zip(W,rows):
            for d in row:
                m &= replies[d]
                if not m:
                    return False
            new.append(m)
        if W == new:
            return True
        W = new
    return False

survivors = []
for t in (4,5):
    pairs = list(combinations(range(t),2))
    index = {p:i for i,p in enumerate(pairs)}
    seen = set()
    st = Counter()
    for e in range(1 << len(pairs)):
        if e in seen:
            continue
        base = [0]*t
        for k in bits(e):
            x,y = pairs[k]
            base[x] |= 1 << y
            base[y] |= 1 << x
        if max(x.bit_count() for x in base) > t-3:
            continue
        for s in permutations(range(t)):
            seen.add(sum(1 << index[tuple(sorted((s[pairs[k][0]],s[pairs[k][1]])))]
                         for k in bits(e)))
        st["cover graph representatives"] += 1
        base = tuple(base)
        F = [m for m in range(1 << t) if 2 <= m.bit_count() <= t-2
             and not p6(add(base,m))]
        # A P6 contains at most three independent vertices. Thus all path
        # constraints on larger layouts follow exactly from these small ones.
        k = len(F)
        badpair = [0]*k
        badtriple = [[0]*k for _ in F]
        for i,j in combinations(range(k),2):
            B = add(add(base,F[i]),F[j])
            if p6(B):
                badpair[i] |= 1 << j
            else:
                for h in range(j+1,k):
                    if p6(add(B,F[h])):
                        badtriple[i][j] |= 1 << h

        def visit(A, chosen, available):
            if connected(A):
                st["connected reduced P6-free layouts"] += 1
                N = tuple(a | (1 << i) for i,a in enumerate(A))
                full = (1 << len(A))-1
                if any((x | y) == full for x,y in combinations_with_replacement(N,2)):
                    st["dominating pair"] += 1
                elif any(dismantles(N, full ^ x) for x in N):
                    st["other winning single guard"] += 1
                elif resists(N):
                    assert not p6(A)
                    st["two-cop-resistant"] += 1
                    survivors.append((t,e,tuple(F[i] for i in chosen),A))
                else:
                    st["other unrestricted two-cop win"] += 1
            if len(A) == 13:
                return
            while available:
                b = available & -available
                available ^= b
                j = b.bit_length()-1
                if any(A[v].bit_count() >= 7 for v in bits(F[j])):
                    continue
                blocked = badpair[j]
                for i in chosen:
                    blocked |= badtriple[i][j]
                visit(add(A,F[j]), chosen+(j,), available & ~blocked)
        visit(base, (), (1 << k)-1)
    assert st["connected reduced P6-free layouts"] == sum(st[key] for key in
           ("dominating pair","other winning single guard","two-cop-resistant",
            "other unrestricted two-cop win"))
    print("Cover size", t, dict(st), flush=True)
print("Resistant reduced layouts:", len(survivors), "first three:", survivors[:3])
```
