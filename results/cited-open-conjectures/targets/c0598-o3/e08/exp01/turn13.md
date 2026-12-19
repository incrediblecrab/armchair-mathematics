```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
m, Q = 7, 127

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def loc(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(C(S,2)))

def pr(T,S):
    y = np.zeros(len(T),np.uint8)
    for h,v in enumerate(S):
        y |= (((T>>v)&1)<<h).astype(np.uint8)
    return y

one = defaultdict(set)
two = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a = [0]*6
    for i,j in zip(p,p[1:]):
        a[i] |= 1<<j
        a[j] |= 1<<i
    one[loc(a,range(5))].add(a[5]&31)
    two[loc(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one = {h:np.array([j not in w for j in range(32)]) for h,w in one.items()}

def forbid(A,T,L,sets):
    for S in sets:
        rr = two.get(loc(A,S))
        if not rr: continue
        x = pr(T,S)
        groups = [np.flatnonzero(x==i).tolist() for i in range(16)]
        bb = [pack(x==i) for i in range(16)]
        for (e,i),bad in rr.items():
            b = ~sum(bb[j] for j in bad)
            if b != -1:
                a = L[e]
                cache = {}
                for j in groups[i]:
                    z = a[j]
                    entry = cache.get(id(z))
                    if entry is None:
                        entry = cache[id(z)] = (z,z&b)
                    a[j] = entry[1]

def root():
    A = [(Q^(1<<i))|(1<<(m+i)) for i in range(m)] + [1<<i for i in range(m)]
    T = np.arange(1<<(2*m),dtype=np.uint32)
    T = T[(T&Q)!=0]
    for S in C(range(2*m),5):
        d = one.get(loc(A,S))
        if d is not None: T = T[d[pr(T,S)]]
    T = np.array([t for t in map(int,T) if (t&Q).bit_count()!=1 or not ((t>>m)&~(t&Q))],dtype=np.uint32)
    n = len(T)
    L = [[(1<<n)-1]*n for _ in range(2)]
    forbid(A,T,L,C(range(2*m),4))
    priv = [pack((T&Q)==1<<i) for i in range(m)]
    for w in priv:
        v = ~(sum(priv)^w)
        for j in bits(w): L[1][j] &= v
    return A,T,L

def project(level,js,n):
    ix = np.array(js,dtype=np.intp)
    cache = {}
    out = []
    for j in js:
        z = level[j]
        if id(z) not in cache:
            raw = np.frombuffer(z.to_bytes((n+7)//8,"little"),dtype=np.uint8)
            cache[id(z)] = pack(np.unpackbits(raw,bitorder="little")[ix])
        out.append(cache[id(z)])
    return out

def extend(G,live,t,maximize=False):
    A,T,L = G
    k = len(A)
    i = np.flatnonzero(T==t).item()
    assert live>>i&1
    js,vs = [],[]
    for e in (0,1):
        for j in bits(L[e][i]&live):
            u = int(T[j])
            # With an active nonprivate r pinned first, select its seven
            # private representatives to maximize their adjacency to r,
            # separately in every color. Independent cross-color classes
            # guarantee that this does not change the pinned core.
            if maximize and e and (u&Q).bit_count()==1 and not ((t>>m)&(u&Q)):
                continue
            js.append(j)
            vs.append(u|(e<<k))
    B = [a|((t>>j&1)<<k) for j,a in enumerate(A)]+[t]
    V = np.array(vs,dtype=np.uint32)
    F = [project(level,js,len(T)) for level in L]
    forbid(B,V,F,(s+(k,) for s in C(range(k),3)))
    return B,V,F

def components(A,B):
    while B:
        c = B&-B
        f = c
        while f:
            s = 0
            for i in bits(f): s |= A[i]
            f = s&B&~c
            c |= f
        yield c
        B ^= c

def obligations(A,T):
    k = len(A)
    M = (1<<k)-1
    pure,cond = {},set()
    for sz in (4,5):
        for S in C(range(k),sz):
            B = sum(1<<i for i in S)
            D = B
            for i in S: D |= A[i]
            cc = list(components(A,B))
            miss = M&~D
            if sz==5:
                if not miss and len(cc)==1:
                    pure.setdefault(pack((T&B)==0),("connected5",S))
            else:
                applies = (T&miss)==miss
                for c in cc: applies &= (T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    # Even q in Q is deletable in the presence of a shadow w:
    # replacing q by w preserves a dominating clique of size <=7,
    # because w sees Q-{q,w} and every old private neighbor of q.
    for v in range(k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.setdefault(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)),("fold",v,j))
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
        miss = M&~(A[v]|1<<v)
        cond.add((pack((T&miss)==0),pack((T&(1<<v))==0),1))
    return pure,cond

def game(A,T,L,live,d,r):
    n,k = len(T),len(A)
    U = live|(((1<<(k-m))-1)<<n)
    cover = [pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>m)<<n) for i in range(k)]
    adj = [(L[1][i]&live)|(1<<i)|((int(t)>>m)<<n) for i,t in enumerate(T)]+cover[m:]
    ps = list(CR(range(k),2))
    ids = {p:j for j,p in enumerate(ps)}
    moves = [sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    large = pack(np.array([(int(t)&Q).bit_count()>=d for t in T],bool))
    large |= sum(1<<(n+v-m) for v in range(m,k) if (A[v]&Q).bit_count()>=d)
    rows = [[(large if b<m else U)&U&~(cover[g]|cover[a]|cover[b]) for g in range(m)] for a,b in ps]
    hist = []
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return ("WIN",row.index(0),*ps[j]),hist,{},0
        qr = [row for row,(_,b) in zip(rows,ps) if b<m]
        active = 0
        for row in qr:
            for z in row: active |= z
        if r is not None and not active>>(n+r-m)&1:
            return ("PIN_NOT_ACTIVE",),hist,{},0
        @lru_cache(None)
        def pre(z):
            v = 0
            for i in bits(z):
                v |= adj[i]
                if v&U==U: break
            return v
        common = []
        for row in rows:
            v = U
            for z in row:
                v &= pre(z)
                if not v: break
            common.append(v)
        pre.cache_clear()
        new = []
        for row,op in zip(rows,moves):
            v = U
            for j in op:
                v &= common[j]
                if not v: break
            new.append([x&v for x in row])
        if new==rows:
            ws = {z:("opening",g,*ps[j]) for j,row in enumerate(rows) for g,z in enumerate(row) if not z>>n}
            if r is not None:
                for j,(a,b) in enumerate(ps):
                    if b>=m: continue
                    for g,z in enumerate(rows[j]):
                        reply = z&cover[r]
                        if not reply>>n: ws.setdefault(reply,("active-reply",g,a,b))
            return ("SURVIVES",),hist,ws,active
        rows = new

def prune(a,w,level):
    if a.bit_count()<=w.bit_count():
        return sum(1<<i for i in bits(a) if not level[i]&w)
    for j in bits(w):
        a &= ~level[j]
        if not a: break
    return a

def reduce(G,d,r):
    A,T,L = G
    live = (1<<len(T))-1
    pure,cond = obligations(A,T)
    co = [a|b for a,b in zip(*L)]
    while True:
        while True:
            old = live
            for w in sorted(pure,key=int.bit_count):
                ws = live&w
                if not ws: return ("NO_WITNESS",pure[w]),live,[],{},0
                live &= ~prune(live&~ws,ws,co)
            for a,w,e in cond:
                live &= ~prune(a&live,w&live,L[e])
            if old==live: break
        out,h,ws,active = game(A,T,L,live,d,r)
        if out[0]!="SURVIVES": return out,live,h,{},0
        if ws.keys()<=pure.keys(): return out,live,h,pure,active
        for w,why in ws.items(): pure.setdefault(w,why)

def orbit_index(T,live,pins,r):
    blocks = defaultdict(list)
    for j in range(m):
        blocks[r==m+j,tuple((t>>j&1,t>>(m+j)&1) for t in pins)].append(j)
    by = defaultdict(list)
    for i in bits(live):
        t = int(T[i])
        key = (t>>(2*m),tuple(tuple(sorted((t>>j&1)+2*(t>>(m+j)&1) for j in g)) for g in blocks.values()))
        by[key].append(i)
    ix = {}
    for vs in by.values():
        u = min(int(T[i]) for i in vs)
        for i in vs: ix[i] = u
    return ix

def split(ix,live,pure):
    return min(((tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count(),why)
                for w,why in pure.items()), key=lambda x:(len(x[0]),x[1],x[0]))

G = root()
todo = []
for d in (1,4,2,3):
    r = m if d==1 else None
    o,l,h,w,a = reduce(G,d,r)
    print("ALL-PRIVATE-INDEPENDENT, seven colors; ROOT",d,len(G[1]),l.bit_count(),o,h,flush=True)
    if o[0]!="SURVIVES": continue
    ix = orbit_index(G[1],l,(),r)
    if r is not None:
        bs,raw,why = split(ix,l,w)
    else:
        z = pack(np.array([(int(t)&Q).bit_count()==d for t in G[1]],bool))&l&a
        bs,raw,why = sorted({ix[i] for i in bits(z)}),z.bit_count(),"minimum active trace"
    print("first pin",d,why,"raw",raw,"orbits",bs,flush=True)
    for t in bs:
        todo.append((d,(t,),m if d==1 else 2*m,G,l))

# Resolve complete families before broadening; depth-first on small splits.
stats = Counter()
while todo and monotonic()-start<257:
    d,pins,r,parent,plive = todo.pop(0)
    B = extend(parent,plive,pins[-1],len(pins)==1 and d!=1)
    o,l,h,w,a = reduce(B,d,r)
    stats[d,len(pins),o[0]] += 1
    print("BRANCH",d,pins,"types",len(B[1]),"live",l.bit_count(),o,h,flush=True)
    if o[0]=="SURVIVES":
        bs,raw,why = split(orbit_index(B[1],l,pins,r),l,w)
        print("mandatory",why,"raw",raw,"orbits",bs,flush=True)
        if len(pins)<4 and len(bs)<=6:
            todo[:0] = [(d,pins+(t,),r,B,l) for t in bs]
print("totals",dict(stats),"pending",[(d,p) for d,p,_,_,_ in todo],flush=True)
```
