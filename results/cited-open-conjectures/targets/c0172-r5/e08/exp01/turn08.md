```python
from itertools import product
from functools import lru_cache
from collections import Counter, defaultdict, deque
from time import monotonic

# Close the two forcing-sector families at arbitrary ring length. A single
# proper core coloring suffices for ALL face markings if the original
# neighborhoods off the path already meet their thresholds.
start = monotonic()
faces = ["065 076 017 167 126 236 346 486 458 568",
         "065 076 017 167 126 286 258 235 345 568"]
letters = list(product(range(4), product(range(2), repeat=3)))

def rows(t, flags, ex):
    p = (0,5,4,3,2,1,6,7,8) if t & 1 else tuple(range(9))
    N = [set() for _ in p]
    for tri in faces[t//2].split():
        a,b,c = (p[int(x)] for x in tri)
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
    A = [-1]*9
    A[0] = 0
    order = (6,7,1,5,2,4,3,8)
    out = set()
    def dfs(j):
        if j == len(order):
            M = [sum(1<<c for c in {A[u] for u in ns}) for ns in N]
            # Require all three hub colors locally; sufficient, not necessary.
            if M[0].bit_count() < 3: return
            if any(M[v].bit_count() < min(3,len(N[v])) for v in (6,7,8)): return
            if not flags[1] and M[3].bit_count() < min(3,len(N[3])): return
            out.add(((A[1],A[2],M[1],M[2]), (A[5],A[4],M[5],M[4])))
            return
        v = order[j]
        for c in range(4):
            if 2 <= v <= 4 and flags[v-2] and c == ex: continue
            if any(A[u] == c for u in N[v]): continue
            A[v] = c
            dfs(j+1)
            A[v] = -1
    dfs(0)
    return out

alphabet = []
for ex in (0,1):
    T = [rows(t,f,ex) for t,f in letters]
    Q = sorted({r for tab in T for l,r in tab})
    I = {q:i for i,q in enumerate(Q)}
    mats = []
    for (t,f),tab in zip(letters,T):
        mat = []
        for q in Q:
            z = 0
            for l,r in tab:
                if (q[:2] == l[:2] and (q[2]|l[2]).bit_count() >= 3
                        and (f[0] or (q[3]|l[3]).bit_count() >= 3)):
                    z |= 1<<I[r]
            mat.append(z)
        mats.append(tuple(mat))
    alphabet.append(mats)
    print("excluded",ex,"seams",len(Q),"distinct letter matrices",len(set(mats)),flush=True)

@lru_cache(maxsize=60000)
def image(z, B):
    out = 0
    while z:
        b = z & -z
        out |= B[b.bit_length()-1]
        z -= b
    return out

@lru_cache(maxsize=60000)
def append(A,B):
    return tuple(image(z,B) for z in A)

def sub(A,B):
    return all(x & y == x for x,y in zip(A,B))

def trace(A):
    return sum((v>>i)&1 for i,v in enumerate(A))

# Key: initial flag, final flag, changes on the read arc, length capped at 3.
# Exactly 0 or 2 flag changes on closure gives every consecutive path,
# including the all-on case. No word cutoff. Domination is safe because
# Boolean matrix multiplication and existence of a diagonal entry are
# monotone. Keep both excluded-color alternatives on the SAME input word.
groups = defaultdict(set)
queue = deque()
examples = {}
counts = Counter()
mind = [10**9]*2
minsum = 10**9
longest = 0

def insert(key, pair, word):
    global minsum, longest
    s,t,ch,k = key
    if k==3 and s==t:
        assert ch in (0,2)
        d = tuple(trace(A) for A in pair)
        for j in (0,1):
            mind[j] = min(mind[j],d[j])
            if not d[j] and j not in examples:
                examples[j] = tuple(letters[h] for h in word)
        minsum = min(minsum,sum(d))
        if not any(d):
            print("No strict simultaneous witness with local hub coverage.",
                  "NOT a disk-test zero. Rebuild as cyclic sequence (sector, flags):",
                  [letters[h] for h in word],flush=True)
            raise SystemExit
    g = groups[key]
    if any(sub(U,pair[0]) and sub(V,pair[1]) for U,V in g):
        return
    g.difference_update([(U,V) for U,V in g if sub(pair[0],U) and sub(pair[1],V)])
    g.add(pair)
    queue.append((key,pair,word))
    counts['insertions'] += 1
    longest = max(longest,len(word))

for j,(_,f) in enumerate(letters):
    ch = int(f[0]!=f[1])+int(f[1]!=f[2])
    insert((f[0],f[2],ch,1),(alphabet[0][j],alphabet[1][j]),(j,))

while queue:
    key,pair,word = queue.popleft()
    if pair not in groups[key]:
        continue
    s,t,c,k = key
    counts['expanded'] += 1
    for j,(_,f) in enumerate(letters):
        if f[0]!=t: continue
        ch = c+int(f[0]!=f[1])+int(f[1]!=f[2])
        if ch>2: continue
        counts['extensions'] += 1
        new = tuple(append(pair[e],alphabet[e][j]) for e in (0,1))
        insert((s,f[2],ch,min(3,k+1)),new,word+(j,))
    if counts['expanded']%100==0 and monotonic()-start>215:
        print("Time stop, no closure claim.",dict(counts),"active",sum(map(len,groups.values())),
              "queue",len(queue),"maximum representative length",longest,flush=True)
        break
else:
    active = Counter()
    final = Counter()
    for (s,t,ch,k),g in groups.items():
        active[k] += len(g)
        if k==3 and s==t:
            for A,B in g:
                final[ch,bool(trace(A)),bool(trace(B))] += 1
    print("FIXED POINT",dict(counts),"active by capped length",dict(active),
          "max representative length",longest,"elapsed",round(monotonic()-start,2))
    print("Closed minima by (flag changes, excluded=hub works, excluded!=hub works):",dict(final))
    print("Smallest traces by exclusion",mind,"smallest joint trace sum",minsum)
    print("First failures of single exclusion modes (not counterexamples):",examples)
```
