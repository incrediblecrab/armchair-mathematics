```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, prod

def chords(rem, n, perfect=False):
    if not rem:
        yield ()
        return
    u, *tail = rem
    if not perfect:
        yield from chords(tail, n)
    for i, v in enumerate(tail):
        if v-u not in (1, n-1):
            for q in chords(tail[:i]+tail[i+1:], n, perfect):
                yield ((u,v),)+q

# Start with C13. Every partial chord matching extends to one leaving
# one vertex: among any three unused vertices two are nonconsecutive.
# Rotate that last vertex to 0. Test all extensions, allowing exactly
# one double strong profile, at the defect of a near-perfect 1-matching.
def graph13(q, w):
    ordinary = {(w+1+2*j)%13 for j in range(6)}
    strong = sorted(set(range(13))-ordinary)
    edges = [frozenset((i,(i+1)%13)) for i in strong]
    adj = [0]*7
    for i,j in combinations(range(7),2):
        a,b = strong[i],strong[j]
        if ((a-b)%13 in (1,2,11,12) or
            any((u in edges[i] and v in edges[j]) or
                (v in edges[i] and u in edges[j]) for u,v in q)):
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    return tuple(adj)

@lru_cache(None)
def fourable(adj):
    order = sorted(range(7),key=lambda i:-adj[i].bit_count())
    classes = [0]*4
    def visit(j):
        if j==7:
            return True
        i = order[j]
        for c, used in enumerate(classes):
            if used & adj[i]:
                continue
            classes[c] |= 1<<i
            if visit(j+1):
                return True
            classes[c] ^= 1<<i
            if not used:
                break
        return False
    return visit(0)

defects = Counter()
worst = None
for q in chords(list(range(1,13)),13,True):
    good = tuple(w for w in range(13) if fourable(graph13(q,w)))
    defects[len(good)] += 1
    if worst is None or len(good)<len(worst[1]):
        worst = (q,good)
print("C13, maximal chord matchings with vertex 0 free:",sum(defects.values()))
print("histogram of number of feasible defect locations:",sorted(defects.items()))
print("minimizer (chords, feasible locations):",worst,flush=True)

# A later cycle has at least one previously colored mate in a connected
# ordering from C13. At most one such port in the entire construction
# can receive a double profile. Rotate that port to 0 and rename its
# two forbidden strong colors to bits 1 and 2. At every other exterior
# port test EVERY state: future (require singleton), or past singleton
# (forbid that strong color). Chord endpoints are not exterior ports.
@lru_cache(None)
def allowed(k,j,A):
    span = 5**j
    pattern = (1<<span)-1
    r = pattern if A.bit_count()==1 else 0
    for c in range(4):
        if not A&(1<<c):
            r |= pattern<<((c+1)*span)
    for h in range(j+1,k):
        s = 5**h
        r = r | (r<<s) | (r<<(2*s)) | (r<<(3*s)) | (r<<(4*s))
    return r

def templates(n):
    out = set()
    for S in range(1<<n):
        bit = lambda i: (S>>(i%n))&1
        if any(bit(i) and bit(i+1) for i in range(n)):
            continue
        if any(not (bit(i-1) or bit(i) or bit(i+1)) for i in range(n)):
            continue
        order = [i for i in range(n) if not bit(i)]
        word = [0]*n
        def dfs(j):
            if j==len(order):
                A = tuple(word[i-1]|word[i] for i in range(n))
                if not A[0]&3:
                    out.add(A)
                return
            i = order[j]
            used = 0
            for d in (-2,-1,1,2):
                used |= word[(i+d)%n]
            for c in (1,2,4,8):
                if not c&used:
                    word[i] = c
                    dfs(j+1)
                    word[i] = 0
        dfs(0)
    return sorted(out,key=lambda a:(sum(x.bit_count() for x in a),a))

for n in (5,8,9):
    tmp = templates(n)
    matches = list(chords(list(range(1,n)),n))
    def reflection(q):
        return tuple(sorted((n-v,n-u) for u,v in q))
    reps = Counter(min(q,reflection(q)) for q in matches)
    stats = Counter()
    bad = []
    for q,mult in reps.items():
        ext = sorted(set(range(1,n))-{v for e in q for v in e})
        k = len(ext)
        left = (1<<(5**k))-1
        for A in tmp:
            if any(A[u]&A[v] for u,v in q):
                continue
            h = left
            for j,v in enumerate(ext):
                h &= allowed(k,j,A[v])
                if not h:
                    break
            left ^= h
            if not left:
                break
        stats[k,"tested"] += mult*5**k
        stats[k,"missed"] += mult*left.bit_count()
        if left and len(bad)<8:
            i = (left&-left).bit_length()-1
            bad.append((q,tuple((i//5**j)%5 for j in range(k)),left.bit_count()))
    print("CYCLE",n,"one anchored past double; pair fixed up to color permutation;",
          "chord systems / reflection classes / eligible profiles:",len(matches),len(reps),len(tmp))
    print("other exterior ports, tested, missed:",
          [(k,stats[k,"tested"],stats[k,"missed"]) for k in range(n-1,-1,-2)])
    print("first exceptions (chords, digits on other exterior ports, misses):",bad,flush=True)
    allowed.cache_clear()

# Size of the full block. Inclusion-exclusion over forbidden F-edges
# uses the matching polynomial of each cycle. For connectivity, split
# at the component of the least-indexed cycle, counted exactly once.
lengths = (8,9,9,5,13)
@lru_cache(None)
def total(mask):
    sizes = [h for i,h in enumerate(lengths) if mask>>i&1]
    n = sum(sizes)
    if n%2:
        return 0
    poly = [1]
    for h in sizes:
        cycle = [h*comb(h-j,j)//(h-j) for j in range(h//2+1)]
        out = [0]*(len(poly)+len(cycle)-1)
        for i,a in enumerate(poly):
            for j,b in enumerate(cycle):
                out[i+j] += a*b
        poly = out
    return sum((-1)**j*a*prod(range(1,n-2*j,2)) for j,a in enumerate(poly))

@lru_cache(None)
def connected(mask):
    t = (mask-1)&mask
    ans = total(mask)
    while t:
        if t & (mask&-mask):
            ans -= connected(t)*total(mask^t)
        t = (t-1)&mask
    return ans
print("all 22 edges free: legal / connected / disconnected:",
      total(31),connected(31),total(31)-connected(31))
```
