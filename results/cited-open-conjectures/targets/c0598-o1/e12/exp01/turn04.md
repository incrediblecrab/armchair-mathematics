```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

# Joint branch test: promoting an extension type to a marked guard can
# invalidate that very type. Iterate deletions without assuming that
# different seed components stay separate in a completion.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def patterns(k):
    tab = {}
    for p in permutations(range(6)):
        A = [0]*6
        for i,j in zip(p,p[1:]):
            A[i] |= 1<<j
            A[j] |= 1<<i
        key = sum((A[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(range(k),2)))
        ms = tuple(A[i] & ((1<<k)-1) for i in range(k,6))
        if k==4:
            ms += (A[4]>>5&1,)
        tab.setdefault(key,set()).add(ms)
    return tab

one,two = patterns(5),patterns(4)

def probe(G,B,focus=None):
    n = len(G)
    old = (1<<n)-1
    def key(sub):
        return sum((G[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(sub,2)))
    clauses = [[b+1 for b in B]]
    for sub in combinations(range(n),5):
        for (h,) in one.get(key(sub),()):
            clauses.append([-(j+1) if h>>i&1 else j+1 for i,j in enumerate(sub)])
    T = []
    with Solver(name='g3',bootstrap_with=clauses) as so:
        so.add_clause([n,-n])
        while so.solve():
            m = so.get_model()[:n]
            T.append(sum(1<<(j-1) for j in m if j>0))
            so.add_clause([-j for j in m])
    T.sort()
    size = len(T)
    ext = ((1<<size)-1)<<n
    on = [sum(1<<(n+i) for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    E = [G[j]|on[j] for j in range(n)] + [t|ext for t in T]
    Z = [(old & ~(G[j]|1<<j)) | (ext & ~on[j]) for j in range(n)] + [
        (old & ~t) | ext for t in T]
    for sub in combinations(range(n),4):
        forb = two.get(key(sub))
        if not forb:
            continue
        groups = [ext]
        for j in sub:
            groups = [g & ~on[j] for g in groups]+[g & on[j] for g in groups]
        for h,w,d in forb:
            rel = E if d else Z
            ban = groups[w]
            if ban:
                for i in bits(groups[h]):
                    rel[i] &= ~ban

    # A possible hole either uses a fresh vertex or is a hole entirely
    # on the old vertices. The former alternative is deliberately relaxed.
    @lru_cache(None)
    def chordal(m):
        while m:
            for i in bits(m):
                s = m & G[i]
                if all(not ((s ^ (1<<j)) & ~G[j]) for j in bits(s)):
                    m ^= 1<<i
                    break
            else:
                return False
        return True

    def components(m):
        while m:
            front = m & -m
            seen = front
            while front:
                adj = 0
                for i in bits(front):
                    adj |= E[i]
                    if not (m & ~seen & ~adj):
                        break
                front = m & adj & ~seen
                seen |= front
            yield seen
            m ^= seen

    def ok_terminal(m):
        return bool(m & ext) or not chordal(m & old)

    pool = old|ext
    history = []
    reasons = Counter()
    while True:
        bad = 0
        # Both guards marked in the seed. Each possible component with
        # no residual target forbids all its roots, even exterior ones.
        # Also test a promoted second guard against each permanent root.
        for v in range(n):
            for D in components(pool & Z[v]):
                for a in range(n):
                    if not ok_terminal(D & Z[a]):
                        if D & old:
                            return size,history,'closed: seed guards',(v,next(bits(D&old)),a),reasons
                        bad |= D
                        break
                if D & old:
                    for a in bits(ext & pool & ~bad):
                        if not ok_terminal(D & Z[a]):
                            bad |= 1<<a
                            reasons['new second guard'] += 1
        # Promote a possible vertex to first guard; it must account for
        # all seed roots outside its N[v], against every seed second guard.
        for v in bits(ext & pool & ~bad):
            for D in components(pool & Z[v]):
                if D & old and any(not ok_terminal(D & Z[a]) for a in range(n)):
                    bad |= 1<<v
                    reasons['new first guard'] += 1
                    break
        history.append((pool.bit_count()-n,bad.bit_count()))
        if not bad:
            break
        pool &= ~bad
    detail = None
    if focus:
        v,x,a = focus
        detail = []
        available = pool & Z[v]
        seen = front = 1<<x
        for depth in range(5):
            detail.append((front.bit_count(),(front & Z[a] & ext).bit_count()))
            adj = 0
            for i in bits(front):
                adj |= E[i]
            front = available & adj & ~seen
            seen |= front
    return size,history,'open',detail,reasons

labels = [8*i for i in range(16)] + [3,1]
S = {1,2} | {8*d+j for d in (1,2,4,8,15) for j in range(8)}
G = tuple(sum(1<<j for j,y in enumerate(labels) if (x^y) in S) for x in labels)
print('square branch',probe(G,(0,1,3,2),(0,16,1)),flush=True)

pairs = list(combinations(range(4),2))
def seed(B,h):
    G = [0]*8
    for i,j in pairs:
        k = pairs.index((i,j))
        for mask,off in ((B,0),(h,4)):
            if mask>>k&1:
                G[off+i] |= 1<<(off+j)
                G[off+j] |= 1<<(off+i)
    for i in range(4):
        G[i] |= 1<<(4+i)
        G[4+i] |= 1<<i
    return tuple(G)

for B,hs in [(62,[0,1,7,11,13,15,30,31,32,35,39,42,43,45,47,62,63]),
             (63,[0,1,7,11,13,15,30,31,63])]:
    for h in hs:
        print('biclique/private masks',B,h,probe(seed(B,h),range(4)),flush=True)
```
