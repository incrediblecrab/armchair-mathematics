```python
from collections import Counter, deque
from functools import lru_cache
import gzip, json, time

t0 = time.monotonic()
with gzip.open("/tmp/c8-interface-8j4nt4qh/census.json.gz", "rt") as fp:
    data = json.load(fp)
D, S, F, actions = (data[k] for k in ("disks", "signatures", "dihedral", "actions"))
K = [m for m in range(128) if m.bit_count() == 3]
ki = {m:i for i,m in enumerate(K)}
ALL = (1 << len(K)) - 1
compatible = [sum(1 << j for j,b in enumerate(K) if not a & b) for a in K]
boundary = [tuple(sum(((m >> v) & 1) << c for c,m in enumerate(s)) for v in range(8)) for s in S]
cycle = [(i, (i+1)%8) for i in range(8)]

def rebuild(d):
    E = cycle.copy()
    n = 8
    for a,b,l in d["ops"]:
        p = [a, *range(n,n+l-1), b]
        E.extend(zip(p,p[1:]))
        n += l-1
    assert n == d["n"] and len({tuple(sorted(e)) for e in E}) == len(E)
    return n,E

def adjacency(n,E):
    A = [[] for _ in range(n)]
    for a,b in E:
        A[a].append(b)
        A[b].append(a)
    return A

# Independent verification: color the original vertices, not the suppressed threads.
def color(n,E,A,bc):
    assert all(c in ki for c in bc)
    dom = [ALL]*n
    out = list(bc)+[0]*(n-8)
    for a,b in E:
        if a < 8 and b < 8:
            if bc[a] & bc[b]:
                return None
        elif a < 8:
            dom[b] &= compatible[ki[bc[a]]]
        elif b < 8:
            dom[a] &= compatible[ki[bc[b]]]
    def fill(left,ds):
        if not left:
            return True
        u = min(left,key=lambda v:ds[v].bit_count())
        rest = left-{u}
        z = ds[u]
        while z:
            bit = z & -z
            z ^= bit
            i = bit.bit_length()-1
            nd = ds.copy()
            for v in A[u]:
                if v in rest:
                    nd[v] &= compatible[i]
            out[u] = K[i]
            if fill(rest,nd):
                return True
        return False
    if not fill(set(range(8,n)),dom):
        return None
    assert out[:8] == list(bc) and all(c.bit_count()==3 for c in out)
    assert all(not out[a] & out[b] for a,b in E)
    return out

def distances(A,u):
    ds = [999]*(2*len(A))
    ds[2*u] = 0
    q = deque([2*u])
    while q:
        x = q.popleft()
        for v in A[x//2]:
            y = 2*v + 1 - (x&1)
            if ds[y] == 999:
                ds[y] = ds[x]+1
                q.append(y)
    return ds

P4 = [(i,i+4) for i in range(4)]
P3 = [(i,(i+3)%8) for i in range(8)]
def profile(ds):
    def bits(pairs,par,lim):
        return sum(1<<i for i,(a,b) in enumerate(pairs) if ds[a][2*b+par]<=lim)
    return (bits(P4,1,5),bits(P4,0,2),bits(P3,0,6),bits(P3,1,1))

girths = Counter()
for d in D:
    n,E = rebuild(d)
    A = adjacency(n,E)
    ds = [distances(A,u) for u in range(n)]
    g = min(ds[u][2*u+1] for u in range(n))
    assert 9 <= g < 999
    girths[g] += 1
    d["profile"] = profile(ds)
    support = sum(1<<j for j,bc in enumerate(boundary) if color(n,E,A,bc) is not None)
    assert support == d["support"]
print("Independent edge-by-edge (7:3) certificate recheck:",len(D)*len(S),
      "disk/signature decisions;",sum(d["support"].bit_count() for d in D),"positive")
print("Disk odd girths:",sorted(girths.items()),flush=True)

def pair_action(pairs,f):
    ids = {frozenset(p):i for i,p in enumerate(pairs)}
    return tuple(ids[frozenset((f[a],f[b]))] for a,b in pairs)
p4 = [pair_action(P4,f) for f in F]
p3 = [pair_action(P3,f) for f in F]
def perm(m,p):
    return sum(1<<v for i,v in enumerate(p) if m & (1<<i))
@lru_cache(None)
def move(m,j):
    return perm(m,actions[j])
def moveprof(p,j):
    a,b,c,d = p
    return perm(a,p4[j]),perm(b,p4[j]),perm(c,p3[j]),perm(d,p3[j])

@lru_cache(None)
def cross2(chords):
    A = adjacency(8,cycle+[p for i,p in enumerate(P3) if chords & (1<<i)])
    return sum(1<<i for i,(u,v) in enumerate(P4) if set(A[u]) & set(A[v]))

# Split a short odd closed walk at every boundary visit. At least one segment
# disagrees in parity with the boundary distance h. Its length l satisfies
# l+h>=9, h<=4. With at most 7 edges total, only (l,h)=(5,4) or (6,3)
# can return to the start: the return length is respectively 2 or 1.
def valid(p,q):
    a,b,c,d = (x|y for x,y in zip(p,q))
    return not ((a & (b|cross2(d))) or (c & d))

for title,group in [("induced C8", [i for i,d in enumerate(D) if not d["chord"]]),
                    ("including chords",list(range(len(D))))]:
    L,R = Counter(), Counter()
    lex,rex = {},{}
    common = (1<<len(S))-1
    for i in group:
        d = D[i]
        key = (d["profile"],d["support"])
        L[key] += 1
        lex.setdefault(key,i)
        for j in range(16):
            k = (moveprof(key[0],j),move(key[1],j))
            R[k] += 1
            rex.setdefault(k,(i,j))
            common &= k[1]
    hist = Counter()
    rejected = 0
    smallest = len(S)+1
    for (p,a),v in L.items():
        for (q,b),w in R.items():
            if not valid(p,q):
                rejected += v*w
                continue
            h = (a&b).bit_count()
            hist[h] += v*w
            if h < smallest:
                smallest = h
                i = lex[(p,a)]
                k,j = rex[(q,b)]
                ex = (i,k,j,a&b)
    assert 0 not in hist and sum(hist.values())+rejected == 16*len(group)**2
    print(title,"valid:",sum(hist.values()),"rejected:",rejected,
          "fewest shared signatures:",smallest,"gluings attaining fewest:",hist[smallest],
          "signatures common to the entire oriented census:",common.bit_count())
    i,k,j,mask = ex
    s = (mask & -mask).bit_length()-1
    b1 = boundary[s]
    b2 = tuple(b1[F[j][v]] for v in range(8))
    def witness(i,bc):
        n,E = rebuild(D[i])
        return color(n,E,adjacency(n,E),bc)
    c1,c2 = witness(i,b1),witness(k,b2)
    assert c1 and c2
    print("minimum-overlap example: ears L,R:",D[i]["ops"],D[k]["ops"],
          "R-to-L boundary:",F[j],"color masks L,R:",c1,c2,
          "seven independent-set boundary masks:",S[s])
    if common:
        print("universal boundary signature:",S[(common&-common).bit_length()-1])
print("elapsed:",round(time.monotonic()-t0,2),flush=True)
```
