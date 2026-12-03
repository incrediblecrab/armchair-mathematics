```python
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations
import time

start = time.monotonic()
C = tuple((i, (i+1) % 8) for i in range(8))
F = [tuple((r+s*i) % 8 for i in range(8)) for s in (1, -1) for r in range(8)]

def adj(n, edges):
    A = [[] for _ in range(n)]
    for u,v in edges:
        A[u].append(v)
        A[v].append(u)
    return A

def distances(A, u):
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

# Interior degree-two paths retain their lengths. All eight boundary labels
# remain terminals, even when their degrees are two.
def threads(n, E):
    A = adj(n,E[8:])
    term = list(range(8))+[v for v in range(8,n) if len(A[v]) != 2]
    ids = {v:i for i,v in enumerate(term)}
    T = []
    for u in term:
        for x in A[u]:
            p,l = u,1
            while x not in ids:
                a,b = A[x]
                p,x,l = x,(a if b == p else b),l+1
            assert x != u
            if u < x:
                T.append((ids[u],ids[x],l))
    return T,len(term)-8

@lru_cache(None)
def inner(h):
    return tuple(permutations(range(8,8+h)))

def key(T,h,f):
    def image(p):
        return tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),l) for a,b,l in T))
    return min(image(f+t) for t in inner(h))

D,seen = [],set()
def grow(n,faces,E,ops,odd):
    A = adj(n,E)
    ds = [distances(A,u) for u in range(n)]
    for fi,face in enumerate(faces):
        for i,u in enumerate(face):
            for j in range(i+1,len(face)):
                if not ops and (i != 0 or j > 4):
                    continue
                v = face[j]
                for l in range(1,min(5,17-n)+1):
                    if l == 1 and v in A[u]:
                        continue
                    d = ds[u][2*v+1-(l&1)]
                    if l+d < 9:
                        continue
                    mid = tuple(range(n,n+l-1))
                    path = (u,)+mid+(v,)
                    e = E+tuple(zip(path,path[1:]))
                    op = ops+((u,v,l),)
                    N = n+len(mid)
                    newodd = odd or d != 999
                    if newodd:
                        T,h = threads(N,e)
                        if key(T,h,F[0]) not in seen:
                            seen.update(key(T,h,f) for f in F)
                            chord = any(a<8 and b<8 for a,b in e[8:])
                            D.append(dict(n=N,E=e,ops=op,chord=chord))
                    if len(op)<3:
                        f1 = face[i:j+1]+mid[::-1]
                        f2 = face[j:]+face[:i+1]+mid
                        grow(N,faces[:fi]+faces[fi+1:]+(f1,f2),e,op,newodd)

grow(8,(tuple(range(8)),),C,(),False)
print("disk counts:",sorted(Counter((len(d["ops"]),d["chord"]) for d in D).items()),flush=True)

K = [m for m in range(128) if m.bit_count() == 3]
ki = {m:i for i,m in enumerate(K)}
nbr = [[j for j,b in enumerate(K) if not a&b] for a in K]
allow = [sum(1<<j for j in row) for row in nbr]
ALL = (1<<35)-1
B = [m for m in range(256) if all(not ((m>>a)&(m>>b)&1) for a,b in C)]
assert len(B)==47
sigset = set()
def walks(w):
    if len(w)==8:
        if w[0] in nbr[w[-1]]:
            sigset.add(tuple(sorted(sum(1<<v for v,i in enumerate(w) if K[i]&(1<<c))
                                    for c in range(7))))
        return
    for i in nbr[w[-1]]:
        walks(w+(i,))
walks((ki[7],ki[56]))
S = sorted(sigset)
sid = {s:i for i,s in enumerate(S)}
BC = [tuple(sum(1<<c for c,m in enumerate(s) if m&(1<<v)) for v in range(8)) for s in S]
assert len(S)==79 and all(m in B for s in S for m in s)

def perm(m,f):
    return sum(1<<v for i,v in enumerate(f) if m&(1<<i))
act = [tuple(sid[tuple(sorted(perm(m,f) for m in s))] for s in S) for f in F]
@lru_cache(None)
def move(m,j):
    return perm(m,act[j])

# On the uncompressed original graph, find actual three-color masks for every
# vertex. Check each positive witness against every original edge.
def color(n,E,A,bc):
    ds = [ALL]*n
    out = list(bc)+[0]*(n-8)
    for u in range(8):
        for v in A[u]:
            if v < 8:
                if bc[u]&bc[v]:
                    return None
            else:
                ds[v] &= allow[ki[bc[u]]]
    def solve(left,dom):
        if not left:
            return True
        u = min(left,key=lambda v:dom[v].bit_count())
        rest = left-{u}
        z = dom[u]
        while z:
            bit = z&-z
            z ^= bit
            i = bit.bit_length()-1
            nd = dom.copy()
            for v in A[u]:
                if v in rest:
                    nd[v] &= allow[i]
            out[u] = K[i]
            if solve(rest,nd):
                return True
        return False
    if not solve(set(range(8,n)),ds):
        return None
    assert all(m.bit_count()==3 for m in out) and all(not out[a]&out[b] for a,b in E)
    return tuple(out)

P4 = [(i,i+4) for i in range(4)]
P3 = [(i,(i+3)%8) for i in range(8)]
def profile(ds):
    def bits(pairs,par,lim):
        return sum(1<<i for i,(a,b) in enumerate(pairs) if ds[a][2*b+par]<=lim)
    return (bits(P4,1,5),bits(P4,0,2),bits(P3,0,6),bits(P3,1,1))

girths,intervals,gaps = Counter(),Counter(),Counter()
for d in D:
    n,E = d["n"],d["E"]
    A = adj(n,E)
    ds = [distances(A,u) for u in range(n)]
    g = min(ds[u][2*u+1] for u in range(n))
    assert 9 <= g < 999
    girths[g] += 1
    d["p"] = profile(ds)
    J = [j for j,bc in enumerate(BC) if color(n,E,A,bc) is not None]
    assert J
    d["m"] = sum(1<<j for j in J)
    for a,b in P4:
        vals = {(BC[j][a]&BC[j][b]).bit_count() for j in J}
        lo = 3 - ds[a][2*b]//2
        hi = min(3,ds[a][2*b+1]//2)
        assert lo<=min(vals)<=max(vals)<=hi
        intervals[min(vals),max(vals)] += 1
        gaps[min(vals)-lo,hi-max(vals)] += 1
print("disk odd girths:",sorted(girths.items()))
print("original-graph extension decisions:",len(S)*len(D),
      "verified positive witnesses:",sum(d["m"].bit_count() for d in D))
print("attained antipodal extrema (numerators /7):",sorted(intervals.items()),
      "gaps from pathwise rational LP bounds (lower,upper):",sorted(gaps.items()),flush=True)

def pair_action(pairs,f):
    ids = {frozenset(p):i for i,p in enumerate(pairs)}
    return tuple(ids[frozenset((f[a],f[b]))] for a,b in pairs)
p4 = [pair_action(P4,f) for f in F]
p3 = [pair_action(P3,f) for f in F]
def moveprof(p,j):
    a,b,c,d = p
    return perm(a,p4[j]),perm(b,p4[j]),perm(c,p3[j]),perm(d,p3[j])
@lru_cache(None)
def cross2(chords):
    A = adj(8,C+tuple(p for i,p in enumerate(P3) if chords&(1<<i)))
    return sum(1<<i for i,(a,b) in enumerate(P4) if set(A[a])&set(A[b]))
def valid(p,q):
    # A crossing odd cycle of length <=7 has a single-side segment whose parity
    # disagrees with boundary distance h. Its length l satisfies l+h>=9.
    # Since a return is needed, (l,h) is (5,4) or (6,3). Detect all length-2
    # returns, including ones whose two boundary edges come from different disks.
    a,b,c,d = (x|y for x,y in zip(p,q))
    return not ((a&(b|cross2(d))) or (c&d))

for name,group in [("induced C8",[i for i,d in enumerate(D) if not d["chord"]]),
                   ("also allowing chords",list(range(len(D))))]:
    L,R = Counter(),Counter()
    lx,rx = {},{}
    common = (1<<len(S))-1
    for i in group:
        d = D[i]
        k = d["p"],d["m"]
        L[k] += 1
        lx.setdefault(k,i)
        for j in range(16):
            k = moveprof(d["p"],j),move(d["m"],j)
            R[k] += 1
            rx.setdefault(k,(i,j))
            common &= k[1]
    hist = Counter()
    rejected = 0
    smallest = len(S)+1
    for (p,a),v in L.items():
        for (q,b),w in R.items():
            shared = a&b
            assert shared  # stronger than necessary, even for girth-rejected pairs
            if not valid(p,q):
                rejected += v*w
                continue
            h = shared.bit_count()
            hist[h] += v*w
            if h < smallest:
                smallest = h
                i = lx[(p,a)]
                k,j = rx[(q,b)]
                ex = i,k,j,shared
    assert sum(hist.values())+rejected==16*len(group)**2
    print(name,"valid:",sum(hist.values()),"rejected:",rejected,"minimum shared:",smallest,
          "gluings at minimum:",hist[smallest],"universal signatures:",common.bit_count())
    i,k,j,mask = ex
    s = (mask&-mask).bit_length()-1
    b1 = BC[s]
    b2 = tuple(b1[F[j][v]] for v in range(8))
    def witness(i,bc):
        n,E = D[i]["n"],D[i]["E"]
        return color(n,E,adj(n,E),bc)
    c1,c2 = witness(i,b1),witness(k,b2)
    assert c1 and c2
    N = D[i]["n"]
    rel = F[j]+tuple(range(N,N+D[k]["n"]-8))
    E = set(tuple(sorted((a,b))) for a,b in D[i]["E"])
    E.update(tuple(sorted((rel[a],rel[b]))) for a,b in D[k]["E"])
    n = N+D[k]["n"]-8
    A = adj(n,E)
    g = min(distances(A,u)[2*u+1] for u in range(n))
    colors = c1+c2[8:]
    assert g>=9 and all(not colors[a]&colors[b] for a,b in E)
    print("minimum example L,R ears:",D[i]["ops"],D[k]["ops"],"right-to-left boundary:",F[j],
          "odd girth:",g,"color masks in union vertex order:",colors,"boundary signature:",S[s])
    if common:
        print("universal signature:",S[(common&-common).bit_length()-1])
print("seconds:",round(time.monotonic()-start,2))
```
