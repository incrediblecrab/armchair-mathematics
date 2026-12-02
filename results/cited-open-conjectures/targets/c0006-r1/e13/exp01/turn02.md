```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb

# All six surviving rooted skeletons from turn 1; regenerate multiplicities
# independently, without using the per-exception profile filters.
skeletons = [
    ((4,),   (0,0,0,0,0), (0,)),
    ((2,4),  (0,1,0,0,0), (2,1)),
    ((2,4),  (0,0,0,1,0), (2,1)),
    ((2,4),  (0,0,0,0,1), (2,1)),
    ((4,4),  (0,0,0,1,0), (0,0)),
    ((4,4),  (0,0,0,0,1), (0,0)),
]

def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i, k-1):
                yield (i,) + tail

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def canonical(A, w):
    # Collapse precisely the false twins, then canonically label weighted types.
    classes = {}
    for i, mask in enumerate(A):
        classes.setdefault(mask, []).append(i)
    groups = list(classes.values())
    w = tuple(sum(w[i] for i in g) for g in groups)
    A = tuple(sum(1 << j for j,g in enumerate(groups) if mask >> g[0] & 1)
              for mask in classes)
    def ranks(keys):
        lookup = {s:i for i,s in enumerate(sorted(set(keys)))}
        return tuple(lookup[s] for s in keys)
    c = ranks(w)
    while True:
        nc = ranks([(c[i],tuple(sorted(c[j] for j in indices(mask))))
                    for i,mask in enumerate(A)])
        if c == nc:
            break
        c = nc
    cells = [[i for i in range(len(A)) if c[i] == j] for j in sorted(set(c))]
    best = None
    for blocks in product(*(permutations(cell) for cell in cells)):
        p = sum(blocks, ())
        key = (tuple(w[i] for i in p),
               tuple(sum(((A[i] >> v) & 1) << j for j,v in enumerate(p)) for i in p))
        if best is None or key < best:
            best = key
    return best

def enumerate_root(q, d, F):
    t = len(q)
    B = tuple(sum(1 << e for e in range(t) if q[e] == i) for i in range(5))
    h = tuple(d[i]+B[i].bit_count() for i in range(5))
    a = tuple(7-t+h[(i+2)%5]+h[(i+3)%5] for i in range(5))
    rows = []
    for i in range(5):
        allowed = []
        for u in range(1 << t):
            if u & (B[i-1] | B[(i+1)%5]):
                continue
            if any(F[e] & u for e in indices(u)):
                continue
            if any(not (F[e] & u) for e in indices(B[i] & ~u)):
                continue
            allowed.append(u)
        assert B[i] in allowed
        choices = []
        for counts in comps(a[i]-1, len(allowed)):
            row = tuple((i,u,n+int(u == B[i])) for u,n in zip(allowed,counts)
                        if n or u == B[i])
            choices.append(row)
        rows.append(choices)

    for selected in product(*rows):
        types = sum(selected, ())
        edeg = tuple(F[e].bit_count() + sum(n for i,u,n in types if u >> e & 1)
                     for e in range(t))
        if max(edeg) > 13 or sum(13-x for x in edeg)+sum(x*y for x,y in zip(a,d)) > 9:
            continue
        p = len(types)
        w = tuple(n for i,u,n in types) + (1,)*t
        A = [sum(1 << j for j,(k,v,_) in enumerate(types)
                 if (k-i)%5 in (1,4) and not u & v) | (u << p) for i,u,n in types]
        A += [sum(1 << j for j,(_,u,_) in enumerate(types) if u >> e & 1) | (F[e] << p)
              for e in range(t)]
        deg = [sum(w[j] for j in indices(mask)) for mask in A]
        if any(deg[j] > 13-d[i] for j,(i,u,n) in enumerate(types)):
            continue
        m2 = sum(x*y for x,y in zip(w,deg))
        assert not m2 % 2
        if not 420 <= m2 <= 424:
            continue
        assert all(not (A[i] & A[j]) for i in range(len(A)) for j in indices(A[i]))
        if any(not (A[i] >> j & 1 or A[i] & A[j]) for i,j in combinations(range(len(A)),2)):
            continue
        if any(n > 1 and not mask for n,mask in zip(w,A)):
            continue
        @lru_cache(None)
        def alpha(mask):
            if not mask:
                return 0
            i = (mask & -mask).bit_length()-1
            rest = mask ^ (1 << i)
            return max(alpha(rest), w[i]+alpha(rest & ~A[i]))
        if alpha((1 << len(A))-1) <= 13:
            yield canonical(A,w)
        alpha.cache_clear()

hosts = set()
for q,d,F in skeletons:
    reps = Counter(enumerate_root(q,d,F))
    hosts.update(reps)
    print("root",q,d,F,"multiplicity assignments",sum(reps.values()),
          "distinct hosts",len(reps),flush=True)

def edges(w,A):
    return sum(w[i]*sum(w[j] for j in indices(mask)) for i,mask in enumerate(A))//2

hosts = sorted(hosts,key=lambda H:(edges(*H),H))
print("Host census by red edge count:",dict(Counter(edges(*H) for H in hosts)))
for idx,(w,A) in enumerate(hosts):
    print("HOST",idx,"m",edges(w,A),"weights",w,"red adjacency masks",A)
print(flush=True)

def verify(word,A):
    n = len(word)
    def red(i,j):
        return (A[word[i]] >> word[j]) & 1
    tri = sum(red(i,j)*red(i,k)*red(j,k) for i,j,k in combinations(range(n),3))
    # Count increasing subsets by exposing their least/greatest vertices
    # alternately, completely independently of the search's rank counters.
    @lru_cache(None)
    def extend(i,j,at_high,left):
        if not left:
            return 1
        if j-i-1 < left:
            return 0
        if at_high:
            return sum(extend(k,j,False,left-1) for k in range(i+1,j) if not red(k,j))
        return sum(extend(i,k,True,left-1) for k in range(i+1,j) if not red(i,k))
    ap = sum(extend(i,j,True,12) for i,j in combinations(range(n),2) if not red(i,j))
    print("ORDER",word)
    print("BITS","".join(str(red(i,j)) for i,j in combinations(range(n),2)))
    print("red triangles",tri,"/",comb(n,3),"blue AP14",ap,"/",comb(n,14),flush=True)
    assert tri == ap == 0

def search(w,A,seconds):
    deadline = monotonic()+seconds
    m = edges(w,A)
    slack = m-210
    n = sum(w)
    left = list(w)
    word = []
    hist = [0]*(n+1)
    trials = 0

    # Process high endpoints j in increasing order and low endpoints i in
    # decreasing order. Paths grow from the inside out, starting at a high
    # vertex. o_i=s witnesses 2s-1 edges ending low; e=s witnesses 2s
    # edges ending high. A blue cell updates (e,o) to (max(e,o),max(o,e+1)).
    # Exactly one counter rises. Its excess rise above 1 consumes slack,
    # as does any unused capacity of a column once that column closes.
    ecol = [min(6,j//2) for j in range(n)]
    orow = [min(6,(n-i)//2) for i in range(n)]
    assert sum(ecol)+sum(orow) == 318
    class Budget(Exception):
        pass
    def dfs(old,budget,bad):
        nonlocal trials
        j = len(word)
        hist[j] += 1
        if j == n:
            assert sum(x-y for x,y in zip(orow,old)) == budget
            return tuple(word)
        for x,number in enumerate(left):
            if not number:
                continue
            trials += 1
            if not trials % 4096 and monotonic() >= deadline:
                raise Budget
            z = old.copy()
            e, b, bad2 = 0,budget,bad
            for i in range(j-1,-1,-1):
                if A[x] >> word[i] & 1:
                    # Saturation at early even column 2r requires the unique
                    # spanning alternating path on 0..2r, whose edge sums
                    # are 2r and 2r-1. Reserve future unsaturable columns.
                    if i+j <= 12:
                        bad2 |= 1 << ((i+j+1)//2)
                    continue
                if e >= 6:
                    break
                o = z[i]
                if o > e:
                    b -= o-e-1
                    e = o
                else:
                    b -= e-o
                    z[i] = e+1
                if b < 0:
                    break
            else:
                b -= ecol[j]-e
                if b < (bad2 >> (j//2+1)).bit_count():
                    continue
                z.append(0)
                left[x] -= 1
                word.append(x)
                viable = True
                if j >= 20:
                    remaining_blue = [sum(c for v,c in enumerate(left) if not mask >> v & 1)
                                      for mask in A]
                    # Every missing unit here must either be a future excess
                    # rise or remain unused, even if all future blue edges help.
                    need = sum(max(0,orow[i]-z[i]-remaining_blue[v]) for i,v in enumerate(word))
                    viable = need <= b
                if viable:
                    hit = dfs(z,b,bad2)
                    if hit is not None:
                        return hit
                word.pop()
                left[x] += 1
        return None
    try:
        hit = dfs([],slack,0)
        return ("HIT" if hit else "EXHAUSTED"),hit,trials,hist
    except Budget:
        return "INCOMPLETE",None,trials,hist

statuses = Counter()
for idx,(w,A) in enumerate(hosts):
    status,hit,trials,hist = search(w,A,185/max(1,len(hosts)))
    statuses[status] += 1
    print("ORDER SEARCH",idx,status,"trials",trials,"accepted prefixes by depth",
          hist[:1+max(i for i,v in enumerate(hist) if v)],flush=True)
    if hit is not None:
        verify(hit,A)
        break
print("Order search summary:",dict(statuses),"/",len(hosts),flush=True)
```
