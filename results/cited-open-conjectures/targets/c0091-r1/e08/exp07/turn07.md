```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, deque
from time import monotonic
from pysat.solvers import Minisat22

# Look for unbounded-height certificates. Restrict the alphabet of row
# symbols, NOT their order, multiplicities or height. An affine plane
# of F2^4 permits four row types in any order on the four marked columns.
P = range(4)
pairs = [(a,b) for a,b in product(P,repeat=2) if a!=b]
cuts = {t:i for i,t in enumerate(product(pairs,repeat=2))}
def rows(q):
    f,g,l,r = q>>3,(q>>2)&1,(q>>1)&1,q&1
    L,I,J,R = 1-f,f,3-g,2+g
    out = []
    for z in product(pairs,repeat=2):
        c = z[0]+z[1]
        if c[L]<2 or c[R]<2 or c[I]==c[J]: continue
        H = [0]*4
        H[L],H[I],H[J],H[R] = l,c[J],c[I],r
        opt = [[v for v in P if v!=c[i] and len({c[i^1],H[i],v})==2]
               for i in range(4)]
        low = sum(1<<cuts[((a,c[0]),(b,c[2]))] for a,b in product(*opt[::2]))
        high = sum(1<<cuts[((c[1],a),(c[3],b))] for a,b in product(*opt[1::2]))
        out.append((c,low,high))
    return out
D = list(map(rows,range(16)))
assert all(len(R)==26 for R in D)
M = [tuple(sum(1<<j for j,(_,lo,_) in enumerate(D[b]) if hi&lo)
           for _,_,hi in D[a]) for a in range(16) for b in range(16)]
@lru_cache(maxsize=180000)
def image(m,z):
    if not z: return 0
    d = z&-z
    return M[m][d.bit_length()-1] | image(m,z^d)
def pack(T):
    return int.from_bytes(b''.join(v.to_bytes(4,'little') for v in T),'little')

start = monotonic()
deadline = start+237
@lru_cache(None)
def rooted(alphabet,a,cap):
    # For each of the two inequivalent exterior phases keep a relation
    # (colour row at a, colour row at current symbol). Swap 2<->3 to
    # halve the starting rows; this fixes all exterior colours.
    anchors = [(ph,i) for ph in (0,1) for i,(c,_,_) in enumerate(D[a^ph])
               if next(v for v in c if v>=2)==2]
    assert len(anchors)==26
    T = tuple(1<<i for ph,i in anchors)
    close = {b:pack([sum(1<<j for j,z in enumerate(M[16*(b^ph)+(a^ph)])
                           if (z>>i)&1) for ph,i in anchors]) for b in alphabet}
    buckets = {(b,e):[] for b in alphabet for e in (0,1)}
    buckets[a,1].append(pack(T))
    Q = deque([(a,T,(a,))])
    made = 1
    depth = 1
    while Q:
        b,T,w = Q.popleft()
        if monotonic()>deadline or made>=cap:
            return "cap",made,depth,()
        if len(w)%2 and not (pack(T)&close[b]):
            return "bad",made,depth,w
        for c in alphabet:
            m,n = 16*b+c,16*(b^1)+(c^1)
            U = tuple(image(m,v) for v in T[:13])+tuple(image(n,v) for v in T[13:])
            k = pack(U)
            bucket = buckets[c,(len(w)+1)%2]
            # Every future transition and the closing test preserve
            # inclusion. A retained harder prefix has the same parity.
            if any((v&k)==v for v in bucket): continue
            bucket[:] = [v for v in bucket if (v&k)!=k]
            bucket.append(k)
            made += 1
            depth = max(depth,len(w)+1)
            Q.append((c,U,w+(c,)))
    return "all",made,depth,()

def test(S,cap):
    S = sorted(S)
    worst,depth = 0,0
    for j,a in enumerate(S):
        # Rotate a putative bad cyclic word to its smallest symbol.
        # Constant XOR of the exterior inputs just renames the phase trials.
        shift = a&3
        status,n,d,w = rooted(tuple(sorted(x^shift for x in S[j:])),a^shift,cap)
        worst,depth = max(worst,n),max(depth,d)
        if status!="all":
            return status,worst,depth,tuple(x^shift for x in w)
    return "all",worst,depth,()

def affine(k):
    spaces = {(0,)}
    for _ in range(k):
        spaces = {tuple(sorted(set(V)|{x^b for x in V}))
                  for V in spaces for b in range(1,16) if b not in V}
    return sorted({tuple(sorted(x^t for x in V)) for V in spaces for t in range(16)})

# If a restricted repair fails, immediately check the *actual* torus.
# Use the four indicated columns and a fifth unflipped column. Recover
# the full ordinary vertex witness and verify the paper's two conditions.
def real_graph(word):
    h,w = len(word),5
    assert h>=3
    mask = [[(q>>1)&1,q>>3,(q>>2)&1,1^(q&1),0] for q in word]
    def V(x,y,t): return 2*((y%h)*w+x%w)+t
    def p(x,y): return (x%w,y%h)
    adj = [set() for _ in range(2*w*h)]
    E = set()
    for y,row in enumerate(mask):
        for x,f in enumerate(row):
            a,b,c,d = p(x,y),p(x+1,y),p(x,y+1),p(x+1,y+1)
            for i,j in [(a,b),(a,c),(b,c) if f else (a,d)]:
                E.add(tuple(sorted((i,j))))
            for u,v in [(V(x,y,0),V(x,y,1)),(V(x,y,1),V(x,y+1,0)),
                        (V(x,y,f),V(x+1,y,1-row[(x+1)%w]))]:
                adj[u].add(v); adj[v].add(u)
    assert all(len(ns)==3 for ns in adj)
    deg = Counter(i for e in E for i in e)
    k = sum(deg[u]==deg[v]==5 for u,v in E)
    def atom(u,t): return 4*u+t+1
    with Minisat22() as s:
        for u,ns in enumerate(adj):
            s.add_clause([atom(u,t) for t in P])
            for i,j in combinations(P,2): s.add_clause([-atom(u,i),-atom(u,j)])
            for v in ns:
                if v>u:
                    for t in P: s.add_clause([-atom(v,t),-atom(u,t)])
            for ts in product(P,repeat=3):
                if len(set(ts))!=2:
                    s.add_clause([-atom(v,t) for v,t in zip(sorted(ns),ts)])
        if not s.solve(): return k,mask,"DIRECT FOUR UNSAT"
        pos = set(s.get_model())
        col = [next(t for t in P if atom(u,t) in pos) for u in range(len(adj))]
    assert all(all(col[v]!=col[u] for v in ns) and len({col[v] for v in ns})==2
               for u,ns in enumerate(adj))
    return k,mask,''.join(map(str,col))

hit = None
for dim,cap in [(1,1800),(2,3500),(3,4500),(4,5000)]:
    A = affine(dim)
    tally = Counter()
    largest = depth = 0
    good,unfinished = [],[]
    for S in A:
        status,n,d,w = test(S,cap)
        tally[status] += 1
        if status=="all":
            largest,depth = max(largest,n),max(depth,d)
            good.append(S)
        elif status=="cap": unfinished.append(S)
        elif hit is None:
            hit = w
            print("joint-phase failure for one placement",w,
                  "direct five-column check",real_graph(w),flush=True)
        if monotonic()>deadline: break
    print("affine dimension",dim,"alphabet size",2**dim,"total alphabets",len(A),
          "outcomes",dict(tally),"largest completed rooted search",largest,
          "deepest retained completed prefix",depth,"seconds",round(monotonic()-start,1),
          flush=True)
    if 0<len(good)<len(A): print("certified alphabets",good[:12],flush=True)
    if unfinished: print("first capped alphabet",unfinished[0],flush=True)
    if monotonic()>deadline: break
```
