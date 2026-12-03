```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import time

# Test a compositional reuse certificate for the larger blocks: retain
# the already colored cycles, put 0 on matching edges, and recolor one
# F-cycle. At each external port the state is either "future" (leave a
# single strong color there) or the single strong color at its past mate.
# A local failure is NOT an unrestricted graph-coloring failure.
start = time.monotonic()

def chords(rem,n):
    if not rem:
        yield ()
        return
    u,*tail = rem
    yield from chords(tail,n)
    for i,v in enumerate(tail):
        if v-u not in (1,n-1):
            for q in chords(tail[:i]+tail[i+1:],n):
                yield ((u,v),)+q

def orbit(q,n):
    return {tuple(sorted(tuple(sorted(((sgn*u+a)%n,(sgn*v+a)%n))) for u,v in q))
            for sgn in (1,-1) for a in range(n)}

@lru_cache(None)
def permitted(k,j,A):
    # Base-5 digit 0 is a future mate, digits 1..4 are past colors.
    span = 5**j
    pattern = (1<<span)-1
    r = pattern if A.bit_count()==1 else 0
    for c in range(4):
        if not (A>>c)&1:
            r |= pattern<<((c+1)*span)
    for h in range(j+1,k):
        w = 5**h
        r = r | (r<<w) | (r<<(2*w)) | (r<<(3*w)) | (r<<(4*w))
    return r

def templates(n):
    # Cyclic F-edges i=(i,i+1). For each maximal set of ordinary-1
    # F-edges, enumerate all induced-color assignments to the others.
    # Maximal suffices: adding 1 where possible can only relax constraints.
    out = []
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
                assert all(a.bit_count() in (1,2) for a in A)
                out.append((S.bit_count(),A))
                return
            i = order[j]
            used = 0
            for d in (-2,-1,1,2):
                used |= word[(i+d)%n]
            for c in (1,2,4,8):
                if not c&used:
                    word[i]=c
                    dfs(j+1)
                    word[i]=0
        dfs(0)
    out.sort(key=lambda t:-t[0])
    return out

def table(n):
    templ = templates(n)
    orbits = {}
    for q in chords(list(range(n)),n):
        if q not in orbits:
            orb = orbit(q,n)
            for x in orb:
                orbits[x]=min(orb)
    weight = Counter(orbits.values())
    stats = Counter()
    examples = []
    # Record chord systems for which every state with at least one
    # past mate extends, and any exceptions to this sufficient rule.
    bad_types = Counter()
    for q,mult in sorted(weight.items(),key=lambda t:(len(t[0]),t[0])):
        X = sorted(set(range(n))-{v for e in q for v in e})
        k = len(X)
        U = (1<<(5**k))-1
        left = U
        # A first odd cycle without an internal chord cannot put only
        # singleton profiles at all its ports: 1 cannot cover every vertex.
        impossible0 = n%2==1 and not q
        if impossible0:
            left ^= 1
        max_residual = None
        for num1,A in templ:
            if num1<n//2 and max_residual is None:
                max_residual = left.bit_count()+int(impossible0)
            if any(A[u]&A[v] for u,v in q):
                continue
            h = left
            for j,v in enumerate(X):
                h &= permitted(k,j,A[v])
                if not h:
                    break
            left ^= h
            if not left:
                break
        if impossible0:
            left |= 1
        misses = left.bit_count()
        if max_residual is None:
            max_residual = misses
        stats[k,"total"] += mult*5**k
        stats[k,"maxmiss"] += mult*max_residual
        stats[k,"miss"] += mult*misses
        stats[k,"miss_with_past"] += mult*(misses-int(bool(left&1)))
        if left:
            bad_types[k] += 1
            if len(examples)<16:
                h = left & ~1 if left & ~1 else left
                i = (h&-h).bit_length()-1
                examples.append((q,tuple((i//5**j)%5 for j in range(k)),misses))
    print("CYCLE",n,"chord matchings / dihedral classes / F-color templates:",
          len(orbits),len(weight),len(templ))
    print("external ports, labeled states, maximum-1 misses, maximal-1 misses, misses with a past mate:",
          [(k,stats[k,"total"],stats[k,"maxmiss"],stats[k,"miss"],stats[k,"miss_with_past"])
           for k in range(n%2,n+1,2)])
    print("bad chord classes by external-port count:",dict(bad_types))
    print("sample (chords in cyclic indices, exterior digits in ascending vertex order, misses):",examples)
    print("elapsed seconds:",round(time.monotonic()-start,1),flush=True)
    permitted.cache_clear()

for n in (5,8,9):
    table(n)
```
