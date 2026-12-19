```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

# On five old vertices, record exactly the neighbor masks at which adding
# the last vertex induces P6. The same table checks compatibility of two
# outside types on four core vertices: one outside vertex is then old.
@lru_cache(None)
def forbidden(rows):
    if any(s.bit_count()>2 for s in rows):
        return ()
    rem = 31
    ends = []
    while rem:
        f = c = rem & -rem
        while f:
            q = 0
            for i in bits(f):
                q |= rows[i]
            f = q & ~c
            c |= f
        e = [i for i in bits(c) if rows[i].bit_count()<=1]
        if not e:
            return ()
        ends.append(e)
        rem ^= c
    if len(ends)>2:
        return ()
    return tuple(sum(1<<j for j in p) for p in product(*ends))

def rows_on(A,S):
    return tuple(sum(1<<j for j,t in enumerate(S) if A[i]>>t&1) for i in S)

def scatter(m,S):
    return sum(1<<S[i] for i in bits(m))

def clauses(A):
    for S in combinations(range(len(A)),5):
        U = sum(1<<j for j in S)
        for f in forbidden(rows_on(A,S)):
            yield U,scatter(f,S)

def build(types):
    A = [12,12,3,3]
    A = add(add(add(A,3),12),48)
    for m in types:
        A = add(A,m)
    return A

def relaxation(A):
    n = len(A)
    ext = []
    bad = list(clauses(A))
    for tail,inc,shared in product(range(1<<(n-7)),range(16),(0,48)):
        m = tail<<7 | inc | shared
        if not shared and any((A[j]&48)==0 and (A[j]&15)!=inc
                              for j in bits(tail<<7)):
            continue
        if all(m&u!=f for u,f in bad):
            ext.append(m)
    # Robber types are indexed by actual core vertex, followed by new masks.
    H = ((1<<n)-1)^112
    outside = ((1<<len(ext))-1)<<n
    active = H | outside
    cover = [A[i]|(1<<i) for i in range(n)] + ext
    reach = [s&H for s in cover[:n]]
    for i in range(n):
        reach[i] |= sum(1<<(n+j) for j,m in enumerate(ext) if m>>i&1)
    for i,m in enumerate(ext):
        reach.append((1<<(n+i)) | (m&H))
    tables = []
    for S in combinations(range(n),4):
        old = rows_on(A,S)
        buckets = [0]*16
        groups = [0]*16
        for j,m in enumerate(ext):
            p = sum(1<<i for i,v in enumerate(S) if m>>v&1)
            buckets[p] |= 1<<(n+j)
        for p in range(16):
            if buckets[p]:
                old5 = tuple((s|(((p>>i)&1)<<4)) for i,s in enumerate(old))+(p,)
                for f in forbidden(old5):
                    if f&16:
                        groups[p] |= buckets[f&15]
        tables.append((S,groups))
    for j,m in enumerate(ext):
        allow = outside
        if not m&48:
            for i,t in enumerate(ext):
                if not t&48 and t&15!=m&15:
                    allow &= ~(1<<(n+i))
        for S,groups in tables:
            p = sum(1<<i for i,v in enumerate(S) if m>>v&1)
            allow &= ~groups[p]
        reach[n+j] |= allow
    assert all((reach[i]>>j)&1 == (reach[j]>>i)&1
               for i,j in combinations(bits(active),2))
    pos = list(combinations_with_replacement(range(n),2))
    index = {p:i for i,p in enumerate(pos)}
    move = [[index[q] for q in {tuple(sorted(w)) for w in product(
                bits(cover[p[0]]),bits(cover[p[1]]))}] for p in pos]
    masked = [sum(1<<j for j in bits(active) if not (c>>i)&1)
              for i in range(n) for c in []]  # overwritten below
    masked = [sum(1<<j for j in bits(active) if cover[j]>>i&1) for i in range(n)]
    W = [active & ~(masked[i]|masked[j]) for i,j in pos]
    src = index[4,5]
    root = 1<<7
    hist = []
    while True:
        hist.append((sum(s.bit_count() for s in W),W[src].bit_count(),bool(W[src]&root)))
        @lru_cache(None)
        def dil(s):
            if not s:
                return 0
            b = s&-s
            return dil(s^b)|reach[b.bit_length()-1]
        T = [dil(s) for s in W]
        V = W[:]
        for j,L in enumerate(move):
            for q in L:
                V[j] &= T[q]
                if not V[j]:
                    break
        if W==V:
            break
        W = V
    branch = []
    if W[src]&root:
        for q in move[src]:
            replies = W[q]&reach[7]
            assert replies
            if replies&H:
                continue
            branch.append((replies.bit_count(),pos[q],
                           tuple(ext[i-n] for i in bits(replies))))
    branch.sort()
    return len(ext),hist,branch

# From turn 10, survival requires simultaneously present neutral components
# of types 15, 3 and 12. Representatives s,t,u have no mutual edges.
# If a forced move has only external replies, branch on one actual witness;
# it becomes available to the mobile cops as well as the robber.
count = Counter()
base = build([15,3,12])
todo = [(base,())]
while todo:
    A,seq = todo.pop()
    ne,hist,branches = relaxation(A)
    status = "cleared" if not hist[-1][2] else ("external_required" if branches else "no_forced_external_reply")
    count[len(seq),status] += 1
    print("extra_vertices",seq,"outside_types",ne,"history",hist,
          "forced_branch",branches[:1],flush=True)
    if hist[-1][2] and branches and len(seq)<2:
        for m in reversed(branches[0][2]):
            todo.append((add(A,m),seq+(m,)))
print("summary",dict(count),flush=True)
```
