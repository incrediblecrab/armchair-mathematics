```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

@lru_cache(None)
def forests(n):
    if not n:
        return ((),)
    return tuple((t,) + rest for k in range(1, n+1)
                 for ch in forests(k-1) for t in [(k, ch)]
                 for rest in forests(n-k) if not rest or t <= rest[0])

def core(f):
    a = []
    def visit(t, ancestors):
        i = len(a)
        a.append(ancestors)
        for u in t[1]:
            visit(u, ancestors | 1 << i)
    for t in f:
        visit(t, 0)
    return tuple(sum(1 << j for j in range(len(a))
                     if j != i and not ((a[i] >> j | a[j] >> i) & 1))
                 for i in range(len(a)))

def bits(m):
    while m:
        q = m & -m
        yield q.bit_length()-1
        m ^= q

# Canonicalize a complement-trivially-perfect graph, returning the
# permutation too so that forced leaf edges on deletions can be lifted.
def canonical(p, S):
    def rec(S):
        todo = S
        parts = []
        while todo:
            start = todo & -todo
            C = front = start
            while front:
                q = front & -front
                front ^= q
                v = q.bit_length()-1
                new = S & ~p[v] & ~C
                C |= new
                front |= new
            todo &= ~C
            v = next(i for i in bits(C) if not p[i] & C)
            ch, order = rec(C ^ (1 << v))
            parts.append(((C.bit_count(), ch), (v,) + order))
        parts.sort()
        return tuple(a for a, _ in parts), sum((o for _, o in parts), ())
    return rec(S)

def first6(g):
    def dfs(v, allowed, depth):
        opts = g[v] & allowed
        if depth == 5:
            return (v, (opts & -opts).bit_length()-1) if opts else None
        avail = allowed & ~g[v]
        for w in bits(opts):
            q = dfs(w, avail, depth+1)
            if q is not None:
                return (v,) + q
        return None
    allv = (1 << len(g))-1
    for v in range(len(g)):
        q = dfs(v, allv ^ (1 << v), 1)
        if q is not None:
            return q

def paired(p, b):
    s = len(p)
    return (tuple(x | 1 << (s+i) for i,x in enumerate(p)) +
            tuple((x << s) | 1 << i | 1 << (2*s) for i,x in enumerate(b)) +
            ((((1 << s)-1) << s),))

def put(b,i,j):
    b[i] |= 1 << j
    b[j] |= 1 << i

def essential(p, mandatory):
    s = len(p)
    if first6(paired(p,mandatory)) is None:
        return tuple(mandatory)
    pairs = list(combinations(range(s),2))
    eid = {e:i+1 for i,e in enumerate(pairs)}
    with Solver(name='g3') as sol:
        for i,j in pairs:
            k = eid[i,j]
            # Register even variables not yet in any nontrivial clause.
            sol.add_clause([k] if mandatory[i] >> j & 1 else [k,-k])
        def model(assume):
            while sol.solve(assumptions=assume):
                b = [0]*s
                for k in sol.get_model():
                    if 0 < k <= len(pairs):
                        put(b,*pairs[k-1])
                q = first6(paired(p,b))
                if q is None:
                    return b
                # Negate precisely the optional part of this induced P6.
                lits = []
                for a,c in combinations(range(6),2):
                    i,j = q[a]-s,q[c]-s
                    if 0 <= i < s and 0 <= j < s:
                        k = eid[min(i,j),max(i,j)]
                        lits.append(-k if c == a+1 else k)
                sol.add_clause(lits)
            return None
        witness = model([])
        if witness is None:
            return None
        must = list(mandatory)
        for i,j in pairs:
            if witness[i] >> j & 1 and not (must[i] >> j & 1):
                if model([-eid[i,j]]) is None:
                    put(must,i,j)
        return tuple(must)

# Additional completion filter. With h and b_i parked, the robber is
# confined to a component C of R-A, A=N(b_i) intersect R. If A is a
# clique, take x in A touching C and move the third cop there. It now
# guards all of A. Each component K of C-N(x) has a common neighbor y
# in C adjacent to x: every y in C adjacent to x is complete or
# anticomplete to K, else h,b_i,x,y,z,w induces P6 for an edge zw in K.
# The cop on b_i can now walk to y. Hence every row A must be nonclique,
# in particular it must contain an extra vertex besides its marked p_i.
#
# For one extra z, enumerate its incidences (Q to representatives, M to
# selected leaves). Every i in M can replace its marked representative
# on the selected subfamily {i} union ([s]-M). Check that entire
# substituted core and lift its essential leaf edges. Encode the union
# of these necessities in incidence-capacity bounds over all extras.
# The resulting relaxation is only a pruning test, not a graph survivor.
good = {(): ()}
minimal_bad = []
catalog = {}
for s in range(1,10):
    S = (1 << s)-1
    numbad = 0
    nonminimal_lower = 0
    for f in forests(s):
        p = core(f)
        assert canonical(p,S)[0] == f
        b = [0]*s
        ok = True
        for v in range(s):
            sub, order = canonical(p,S ^ (1 << v))
            low = good.get(sub)
            if low is None:
                ok = False
                break
            for i, x in enumerate(low):
                for j in bits(x):
                    b[order[i]] |= 1 << order[j]
        if not ok:
            continue
        for i,j in combinations(range(s),2):
            if not (p[i] >> j & 1) and p[i] != p[j]:
                put(b,i,j)
        low = essential(p,b)
        if low is None:
            numbad += 1
            minimal_bad.append(p)
            continue
        good[f] = low
        nonminimal_lower += first6(paired(p,low)) is not None
        if s >= 4:
            catalog.setdefault(s,[]).append((p,low))
    print("order",s,"cores",len(forests(s)),"extendible paired cores",
          sum(f in good for f in forests(s)), "new minimal obstructions",numbad,
          "essential edges alone insufficient",nonminimal_lower,flush=True)
print("minimal forbidden representative adjacency masks:",minimal_bad,flush=True)

# Tabulate the stronger row requirement before attempting completions.
# A leaf has cap-2-internal_degree slots for extras; each needs >=1.
# If total slots equals number of extras, every extra MUST be private.
# Then every replacement must be allowed, not just the first transversal.
def private_options(p,b,cap):
    s = len(p)
    S = (1 << s)-1
    ans = []
    for i in range(s):
        opts = []
        for Q in range(1<<s):
            if any(p[j].bit_count()+2 > cap for j in bits(Q)):
                continue
            qdeg = Q.bit_count()+1
            if qdeg > cap:
                continue
            mask = Q & ~(1<<i)
            a = tuple(mask if j==i else
                      ((p[j] & ~(1<<i)) | (((Q>>j)&1)<<i)) for j in range(s))
            try:
                f,order = canonical(a,S)
            except StopIteration:
                continue
            low = good.get(f)
            if low is None:
                continue
            # This routine is called only with total capacity tight;
            # there is no capacity for an additional leaf-leaf edge.
            if any(any(not (b[order[u]] >> order[v] & 1) for v in bits(x))
                   for u,x in enumerate(low)):
                continue
            # Check the whole seed + z, retaining the ORIGINAL p_i too.
            g = list(paired(p,b))
            z = len(g)
            adj = Q | 1 << (s+i)
            for u in bits(adj):
                g[u] |= 1 << z
            g.append(adj)
            if first6(g) is None:
                opts.append(Q)
        ans.append(tuple(opts))
    return ans

for s,ls in catalog.items():
    for cap in (7,8,9):
        for d in range(s,cap+1):
            t = 23-d-s
            ncap = nrow = tight = tightfail = 0
            tightdetails = []
            for p,b in ls:
                rem = tuple(cap-2-x.bit_count() for x in b)
                if (max(x.bit_count()+1 for x in p)>cap or min(rem)<0
                    or sum(rem)<t):
                    continue
                ncap += 1
                if min(rem)<1:
                    continue
                nrow += 1
                if sum(rem) != t:
                    continue
                tight += 1
                opts = private_options(p,b,cap)
                # With just one extra in a row it MUST miss p_i.
                counts = [sum(rem[i]>1 or not (Q>>i&1) for Q in qs)
                          for i,qs in enumerate(opts)]
                if not all(counts):
                    tightfail += 1
                tightdetails.append((p,rem,counts))
            print((cap,d,s),"capacity,row-nonclique capacity,tight,tight ruled out",
                  (ncap,nrow,tight,tightfail),flush=True)
            if tightdetails:
                print(" tight (core, extra row sizes, one-extra mask counts):",
                      tightdetails,flush=True)
```
