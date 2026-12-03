```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
m = 7
Q = (1 << m) - 1

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def loc(A, S):
    return sum((A[i] >> j & 1) << h for h, (i,j) in enumerate(C(S,2)))

def pr(T,S):
    a = np.zeros(len(T), np.uint8)
    for h,v in enumerate(S):
        a |= (((T >> v) & 1) << h).astype(np.uint8)
    return a

one = defaultdict(set)
two = defaultdict(lambda: defaultdict(set))
for p in permutations(range(6)):
    if p[0] > p[-1]: continue
    a = [0]*6
    for i,j in zip(p,p[1:]):
        a[i] |= 1<<j
        a[j] |= 1<<i
    one[loc(a, range(5))].add(a[5]&31)
    two[loc(a, range(4))][a[4]>>5, a[4]&15].add(a[5]&15)
one = {h:np.array([j not in w for j in range(32)]) for h,w in one.items()}

def add(A,t):
    return [a | ((t>>i&1)<<len(A)) for i,a in enumerate(A)] + [t]

def pairs(A,T,L,sets):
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
                # Apply the same restriction once for each previously
                # identical row in this group; keep shared integers shared.
                cache = {}
                for j in groups[i]:
                    z = a[j]
                    ident = id(z)
                    ent = cache.get(ident)
                    if ent is None:
                        ent = (z,z&b)
                        cache[ident] = ent
                    a[j] = ent[1]

def root():
    A = [(Q^(1<<i))|(1<<(m+i)) for i in range(m)]
    A += [(1<<i)|((Q^(1<<i))<<m) for i in range(m)]
    T = np.arange(1<<(2*m),dtype=np.uint32)
    T = T[(T&Q)!=0]
    for S in C(range(2*m),5):
        d = one.get(loc(A,S))
        if d is not None: T = T[d[pr(T,S)]]
    # Replacing one private representative leaves a six-clique.
    # Since a 6-clique plus one isolate was closed in turn 10,
    # every private transversal must be complete.
    T = np.array([t for t in map(int,T)
                  if (t&Q).bit_count()!=1 or ((t>>m)|(t&Q))==Q],dtype=np.uint32)
    n = len(T)
    L = [[(1<<n)-1]*n for _ in range(2)]
    pairs(A,T,L,C(range(2*m),4))
    priv = [pack((T&Q)==1<<i) for i in range(m)]
    for i,w in enumerate(priv):
        v = ~(sum(priv)^w)
        for j in bits(w): L[0][j] &= v
    return A,T,L

def project_rows(level,js,n):
    ix = np.array(js,dtype=np.intp)
    cache = {}
    out = []
    for j in js:
        z = level[j]
        h = id(z)
        if h not in cache:
            raw = np.frombuffer(z.to_bytes((n+7)//8,"little"),dtype=np.uint8)
            cache[h] = pack(np.unpackbits(raw,bitorder="little")[ix])
        out.append(cache[h])
    return out

def extend(A,T,L,t):
    k = len(A)
    i = np.flatnonzero(T==t).item()
    js = []
    vs = []
    for e in (0,1):
        for j in bits(L[e][i]):
            js.append(j)
            vs.append(int(T[j])|(e<<k))
    B = add(A,t)
    V = np.array(vs,dtype=np.uint32)
    F = [project_rows(level,js,len(T)) for level in L]
    pairs(B,V,F,(s+(k,) for s in C(range(k),3)))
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
    pure = {}
    cond = set()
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
                if applies.any():
                    cond.add((pack(applies),pack((T&B)==0),0))
    for v in range(m,k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.setdefault(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)),("fold",v,j))
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
    for j in range(k):
        miss = M&~(A[j]|1<<j)
        cond.add((pack((T&miss)==0),pack((T&(1<<j))==0),1))
    return pure,cond

def game(A,T,L,live):
    k = len(A)
    n = len(T)
    U = live|(((1<<(k-m))-1)<<n)
    cover = [pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>m)<<n) for i in range(k)]
    adj = [(L[1][i]&live)|(1<<i)|((int(t)>>m)<<n) for i,t in enumerate(T)]+cover[m:]
    ps = list(CR(range(k),2))
    ids = {p:j for j,p in enumerate(ps)}
    moves = [sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    rows = [[U&~(cover[g]|cover[a]|cover[b]) for g in range(m)] for a,b in ps]
    hist = []
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return ("WIN",row.index(0),*ps[j]),hist,{}
        @lru_cache(None)
        def pre(z):
            v=0
            for i in bits(z):
                v |= adj[i]
                if v&U==U: break
            return v
        common=[]
        for row in rows:
            v=U
            for z in row:
                v &= pre(z)
                if not v: break
            common.append(v)
        pre.cache_clear()
        new=[]
        for row,op in zip(rows,moves):
            v=U
            for j in op:
                v &= common[j]
                if not v: break
            new.append([x&v for x in row])
        if new==rows:
            return ("SURVIVES",),hist,{z:("opening",g,*ps[j]) for j,row in enumerate(rows)
                                        for g,z in enumerate(row) if not z>>n}
        rows=new

def reduce(A,T,L):
    live=(1<<len(T))-1
    pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    def prune(applies,w,level):
        if not applies: return 0
        # The relation is symmetric, so use the cheaper direction.
        if applies.bit_count()<=w.bit_count():
            rm=0
            for i in bits(applies):
                if not level[i]&w: rm |= 1<<i
            return rm
        missing=applies
        for j in bits(w):
            missing &= ~level[j]
            if not missing: break
        return missing
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                ws=w&live
                if not ws: return ("NO_WITNESS",pure[w]),live,[],{}
                live &= ~prune(live&~ws,ws,co)
            for applies,w,e in cond:
                live &= ~prune(applies&live,w&live,L[e])
            if live==old: break
        out,h,ws=game(A,T,L,live)
        if out[0]!="SURVIVES": return out,live,h,{}
        if ws.keys()<=pure.keys(): return out,live,h,pure
        for w,why in ws.items(): pure.setdefault(w,why)

def split(T,live,pins,pure):
    blocks=defaultdict(list)
    for i in range(m):
        blocks[tuple((t>>i&1,t>>(m+i)&1) for t in pins)].append(i)
    by=defaultdict(list)
    for i in bits(live):
        t=int(T[i])
        key=(t>>(2*m),tuple(tuple(sorted((t>>j&1)+2*(t>>(m+j)&1) for j in g)) for g in blocks.values()))
        by[key].append(i)
    ix={i:min(int(T[j]) for j in js) for js in by.values() for i in js}
    opts=[(tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count(),why)
          for w,why in pure.items()]
    return min(opts,key=lambda x:(len(x[0]),x[1],x[0])) if opts else ((),0,None)

def walk(G,pins):
    A,T,L=G
    out,live,h,pure=reduce(A,T,L)
    print("complete-private 7",pins,"types",len(T),"live",live.bit_count(),out,h,flush=True)
    if out[0]!="SURVIVES": return
    bs,raw,why=split(T,live,pins,pure)
    print("mandatory",why,"raw",raw,"orbits",bs,flush=True)
    if not bs or len(bs)>16 or len(pins)>=3: return
    js=list(bits(live))
    H=(A,T[js],[project_rows(level,js,len(T)) for level in L])
    for j,t in enumerate(bs):
        if monotonic()-start>252:
            print("pending",pins,bs[j:],flush=True)
            return
        walk(extend(*H,t),pins+(t,))

G=root()
print("root relation built",len(G[1]),"elapsed",round(monotonic()-start,1),flush=True)
walk(G,())
```
