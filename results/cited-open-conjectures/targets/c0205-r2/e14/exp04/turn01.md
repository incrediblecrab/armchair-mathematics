```python
from itertools import combinations
from collections import Counter

n = 14
V = (1 << n) - 1
starts = [0, 0, 2, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13]
lengths = [4, 5, 4, 4, 4, 5, 5, 5, 5, 5, 4, 4, 4, 5]
diag = (0, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 1)
# Relabel columns by their matched row, so the seed diagonal is the identity.
A = [sum(1 << j for j in range(n) if (diag[j]-s) % n < d)
     for s, d in zip(starts, lengths)]
assert all(a >> i & 1 for i, a in enumerate(A))
col = [sum(a >> j & 1 for a in A) for j in range(n)]
H = [(i,j) for i in range(n) for j in range(n)
     if A[i] >> j & 1 and lengths[i] == col[j] == 5]
F = [(i,j) for i in range(n) for j in range(n)
     if A[i] >> j & 1 and lengths[i] == col[j] == 4]
assert (len(H),len(F)) == (15,8)
assert all(lengths[i] != col[i] for i in range(n))

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

mixed = A.copy()
for i,j in H+F:
    mixed[i] ^= 1 << j
mu = [0]*(1 << n)
for x in range(1,1 << n):
    b = x & -x
    mu[x] = mu[x-b] | mixed[b.bit_length()-1]

# Bit positions index cuts (L,S,R) with |S|=2, both shores nonempty,
# and no permanent mixed cell from L to R. A separator of size <2 can
# be padded to size 2 while retaining one vertex on each shore.
cuts = []
for s,t in combinations(range(n),2):
    rest = V ^ (1 << s) ^ (1 << t)
    left = (rest-1) & rest
    while left:
        right = rest ^ left
        if not mu[left] & right:
            cuts.append((left,right))
        left = (left-1) & rest
allcuts = (1 << len(cuts))-1
cross = [[sum(1 << k for k,(l,r) in enumerate(cuts)
              if l >> i & 1 and r >> j & 1) for j in range(n)] for i in range(n)]
hc = [cross[i][j] for i,j in H]
fc = [cross[i][j] for i,j in F]

def forest(keep):
    parent = list(range(2*n))
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for e in keep:
        i,j = H[e]
        a,b = root(i),root(n+j)
        if a == b:
            return False
        parent[a] = b
    return True

def zero_one(keep):
    pre = [allcuts]
    for e in keep:
        pre.append(pre[-1] & ~hc[e])
    post = allcuts
    one = []
    for k in reversed(range(len(keep))):
        e = keep[k]
        one.append(pre[k] & post & hc[e])
        post &= ~hc[e]
    return pre[-1], one

fok = []
fzero = []
for rem in range(256):
    keep = [e for e in range(8) if not rem >> e & 1]
    fok.append(any(len({F[e][0] for e in es}) == len({F[e][1] for e in es}) == 3
                   for es in combinations(keep,3)))
    z = allcuts
    for e in keep:
        z &= ~fc[e]
    fzero.append(z)

def replay(rows):
    out = [a & ~(1 << i) for i,a in enumerate(rows)]
    sets = [sum(1 << i for i in ss) for t in (0,1,2) for ss in combinations(range(n),t)]
    def reach(start, s, omit=None):
        seen = front = 1 << start
        while front:
            nxt = 0
            for i in indices(front):
                a = out[i]
                if omit is not None and i == omit[0]:
                    a &= ~(1 << omit[1])
                nxt |= a
            front = nxt & ~(s | seen)
            seen |= front
        return seen
    strong = sum(all(reach(i,s) == (V ^ s) for i in indices(V ^ s)) for s in sets)
    cert = {}
    if strong == len(sets):
        for i,a in enumerate(out):
            for j in indices(a):
                for s in sets:
                    if not s & ((1 << i)|(1 << j)) and not reach(i,s,(i,j)) >> j & 1:
                        cert[(i,j)] = tuple(indices(s))
                        break
    return strong,cert

strong,cert = replay(A)
z,one = zero_one(list(range(15)))
assert not z & fzero[0]
assert (strong,len(cert)) == (106,36)
assert sum(bool(b & fzero[0]) for b in one) == len(cert)-(49-15)
print("seed: cuts avoiding permanent mixed cells =",len(cuts),
      "strong deletions =",strong,"critical arcs =",len(cert),flush=True)

choices = []
for i,j in H:
    opts = []
    for f,(u,v) in enumerate(F):
        if not (A[i] >> v & 1 or A[u] >> j & 1):
            add = (1 << (n*i+v)) | (1 << (n*u+j))
            opts.append((1 << f,add,cross[i][v] | cross[u][j]))
    choices.append(opts)

for depth in range(2,6):
    counts = Counter()
    hist = Counter()
    best = [-1,None]
    for deleted in combinations(range(15),depth):
        keep = [e for e in range(15) if e not in deleted]
        acyclic = forest(keep)
        if acyclic:
            z,one = zero_one(keep)
        seen = set()
        def visit(t, used, added, live):
            if t < depth:
                for f,ab,killed in choices[deleted[t]]:
                    if not (used & f or added & ab):
                        visit(t+1,used|f,added|ab,live & ~killed)
                return
            key = (used,added)
            if key in seen:
                return
            seen.add(key)
            counts["distinct"] += 1
            if not acyclic:
                return
            counts["forest"] += 1
            if not fok[used]:
                return
            counts["forest+matching"] += 1
            live &= fzero[used]
            if live & z:
                return
            counts["strong"] += 1
            score = sum(bool(live & b) for b in one)
            hist[score] += 1
            if score > best[0]:
                rows = A.copy()
                for e in deleted:
                    i,j = H[e]
                    rows[i] ^= 1 << j
                for f in indices(used):
                    i,j = F[f]
                    rows[i] ^= 1 << j
                for ij in indices(added):
                    i,j = divmod(ij,n)
                    rows[i] |= 1 << j
                best[:] = [score,rows]
        visit(0,0,0,allcuts)
    print("depth",depth,"counts",dict(counts),"heavy-critical histogram",sorted(hist.items()),
          "required",15-depth,flush=True)
    if best[1] is not None:
        strong,cert = replay(best[1])
        assert strong == 106 and len(cert) == 49-(15-depth)+best[0]
        print("best direct replay: diagonal-contracted augmented row masks",best[1],
              "strong deletions",strong,"critical",len(cert),"/49",flush=True)
        if len(cert) == 49:
            print("COUNTEREXAMPLE degree pairs (in,out)",
                  [(sum(a >> i & 1 for a in best[1])-1,b.bit_count()-1)
                   for i,b in enumerate(best[1])],"arc separators",cert,flush=True)
```
