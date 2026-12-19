```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod
from fractions import Fraction
import base64, json, zlib
import numpy as np

def lut(cols):
    a = np.zeros(1 << len(cols), np.uint16)
    for i, c in enumerate(cols):
        a[1 << i:2 << i] = a[:1 << i] ^ c
    return a

@lru_cache(None)
def geom(r, s):
    x = np.arange(1 << (2*r), dtype=np.uint16)
    lo = (len(x)-1)//3
    dual = ((x & lo) << 1) | ((x >> 1) & lo)
    par = np.array([i.bit_count() % 2 for i in range(len(x))], np.uint16)
    q = par[x & (x >> 1) & lo]
    if s:
        q ^= par[x >> (2*r-2)]
    return x, dual, par, q

def order(r, s):
    if r == 0:
        assert not s
        return 1
    return 2**(1+r*(r-1))*(2**r-(-1)**s)*prod(4**i-1 for i in range(1,r))

def profile(g, x, dual, par, q):
    N = lut(g)^x
    w = x
    c = q.astype(np.uint32)
    ht = np.zeros(len(x), np.uint32)
    le = ht.copy()
    for j in range(1,len(g)+1):
        le += (w != 0)
        w = N[w]
        ht[w] = j
        c |= par[dual & w].astype(np.uint32) << j
        if not w.any():
            break
    assert not w.any()
    keys, counts = np.unique((c*16+ht)*16+le, return_counts=True)
    return keys.tobytes(), counts.tobytes()

# Use the independently certified numbers of full-O unipotent classes
# from turn 3: once this many distinct profiles occur, no bucket can split.
known = [[1,3,5,12,20,39], [1,2,5,10,20]]
unip = {(0,0): [((),1)]}
for s in (0,1):
    previous = [((1,2),1)]
    unip[1,s] = [(g,order(1,s)//n) for g,n in previous]
    for r in range(2,len(known[s])+1):
        x,dual,par,q = geom(r,s)
        y,dual0,par0,q0 = geom(r-1,s)
        buckets = {}
        for h,hsize in previous:
            N0 = lut(h)^y
            image = np.unique(N0)
            red = np.full(len(y),65535,np.uint16)
            for t in range(len(y)):
                if red[t]==65535:
                    red[t^image]=t
            roots = y[(N0==0)&(q0==1)&(red!=0)]
            dualroots = dual0[roots]
            pending = set(map(int,np.unique(red)))
            while pending:
                t = min(pending)
                orbit = {t}
                queue = [t]
                for v in queue:
                    for w in np.unique(red[v ^ roots[par0[v & dualroots]!=0]]):
                        w = int(w)
                        if w not in orbit:
                            orbit.add(w)
                            queue.append(w)
                pending.difference_update(orbit)
                g = (1, 2^(t<<2)^int(q0[t])) + tuple(
                    (z<<2)^int(par0[z & dual0[t]]) for z in h)
                key = profile(g,x,dual,par,q)
                buckets.setdefault(key,[g,0])[1] += hsize*len(image)*len(orbit)
        assert len(buckets)==known[s][r-1], (r,s,len(buckets),known[s][r-1])
        previous = []
        for g,countP in buckets.values():
            fixed = np.count_nonzero((lut(g)==x)&(q==0))-1
            size, rem = divmod((len(x)-int(q.sum())-1)*countP,int(fixed))
            assert rem==0 and order(r,s)%size==0
            previous.append((g,size))
        assert sum(size for g,size in previous)==2**(2*r*(r-1))
        unip[r,s] = [(g,order(r,s)//n) for g,n in previous]

print("UNIP",base64.b85encode(zlib.compress(json.dumps(
    [(r,s,v) for (r,s),v in unip.items()],separators=(',',':')).encode(),9)).decode(),flush=True)

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def pmul(a,b):
    c = 0
    while b:
        if b&1:
            c ^= a
        a <<= 1
        b >>= 1
    return c

irr, blocks = [], []
for d in range(1,13):
    for f in range((1<<d)+1,2<<d,2):
        if all(rem(f,h) for h in irr if 2*(h.bit_length()-1)<=d):
            irr.append(f)
            h = int(bin(f)[2:][::-1],2)
            if f==h and d>1:
                blocks.append((d//2,-1,f))
            elif f<h and d<=6:
                blocks.append((d,1,f))
blocks.sort()

def partitions(n, top):
    if not n:
        yield ()
    for i in range(1,min(top,n)+1):
        for p in partitions(n-i,i):
            yield (i,)+p

def centralizer(d,eps,p):
    q = 2**d
    mult = Counter(p)
    e = sum(sum(i>=j for i in p)**2 for j in range(1,max(p)+1))
    e -= sum(a*(a+1)//2 for a in mult.values())
    return q**e*prod(q**i-eps**i for a in mult.values() for i in range(1,a+1))

def echelon(rows):
    basis = {}
    for z in rows:
        while z:
            p = z.bit_length()-1
            if p not in basis:
                basis[p] = z
                break
            z ^= basis[p]
    return basis

@lru_cache(None)
def component(f,eps,j):
    p = 1
    for _ in range(j):
        p = pmul(p,f)
    n = p.bit_length()-1
    a = tuple(1<<i for i in range(1,n)) + (p^(1<<n),)
    A = lut(a)
    if eps==1:
        inv = np.empty_like(A)
        inv[A] = np.arange(len(A),dtype=np.uint16)
        b = tuple(sum(((int(inv[1<<i]) >> k)&1)<<i for i in range(n)) for k in range(n))
        g = a + tuple(z<<n for z in b)
        q = np.array([(z & (z>>n)).bit_count()%2 for z in range(1<<(2*n))],np.uint16)
        return g,q

    # A cyclic self-reciprocal primary block. Solve Q(Av)=Q(v)
    # on single basis vectors and their pair sums and require nonsingularity.
    pairs = list(combinations(range(n),2))
    units = [1<<i for i in range(n)]
    tests = units + [(1<<i)^(1<<k) for i,k in pairs]
    def mons(v):
        return v | sum((1<<(n+t)) for t,(i,k) in enumerate(pairs)
                       if (v>>i)&(v>>k)&1)
    eq = echelon(mons(int(A[v]))^mons(v) for v in tests)
    null = []
    for i in range(len(tests)):
        if i not in eq:
            z = 1<<i
            for k,row in sorted(eq.items()):
                z |= ((row&z).bit_count()%2)<<k
            null.append(z)
    for mask in range(1,1<<len(null)):
        z = 0
        for i,col in enumerate(null):
            if (mask>>i)&1:
                z ^= col
        gram = [0]*n
        for t,(i,k) in enumerate(pairs):
            if (z>>(n+t))&1:
                gram[i] |= 1<<k
                gram[k] |= 1<<i
        if len(echelon(gram))==n:
            q = np.array([(z&mons(v)).bit_count()%2 for v in range(len(A))],np.uint16)
            assert np.array_equal(q,q[A])
            return a,q
    raise AssertionError(("no nonsingular form",f,j))

def classes(m,start=0,parts=(),cen=1,sign=0):
    if m or not sign:
        for h,c in unip[m,sign]:
            yield [(h,geom(m,sign)[3])]+parts_as_blocks(parts),cen*c
    for i in range(start,len(blocks)):
        d,eps,f = blocks[i]
        if d>m:
            break
        for k in range(1,m//d+1):
            for p in partitions(k,k):
                yield from classes(m-d*k,i+1,parts+((f,eps,p),),
                                   cen*centralizer(d,eps,p),sign^int(eps<0 and k%2))

def parts_as_blocks(parts):
    return [component(f,eps,j) for f,eps,p in parts for j in p]

def hyperbolic_table(m, pieces):
    x = geom(m,0)[0]
    q = np.zeros_like(x)
    g = []
    for cols,qq in pieces:
        off = len(g)
        q ^= qq[(x>>off)&(len(qq)-1)]
        g.extend(v<<off for v in cols)
    assert len(g)==2*m
    A = lut(g)
    assert np.array_equal(q,q[A])
    U = x
    ee,ff = [],[]
    for _ in range(m):
        e = int(U[(U!=0)&(q[U]==0)][0])
        bu = q[U^e]^q[U]
        f = int(U[(bu!=0)&(q[U]==0)][0])
        ee.append(e)
        ff.append(f)
        U = U[(bu==0)&(q[U^f]==q[U])]
    T = lut(ee+ff)
    inv = np.empty_like(T)
    inv[T] = x
    assert np.array_equal(q[T],geom(m,0)[2][x & (x>>m)])
    return inv[A[T]]

def spaces(m):
    families = [[],[]]
    for a in range(m+1):
        for piv in combinations(range(m),a):
            free = [j for j in range(m) if j not in piv]
            positions = [(i,j) for i,p in enumerate(piv) for j in free if j>p]
            edges = list(combinations(range(a),2))
            t = np.arange(1<<len(edges),dtype=np.uint16)
            graphs = np.zeros((len(t),a),np.uint16)
            for k,(i,j) in enumerate(edges):
                bit = (t>>k)&1
                graphs[:,i] ^= bit<<piv[j]
                graphs[:,j] ^= bit<<piv[i]
            for mask in range(1<<len(positions)):
                u = [1<<p for p in piv]
                for k,(i,j) in enumerate(positions):
                    u[i] |= ((mask>>k)&1)<<j
                R = [(1<<j) | sum(((v>>j)&1)<<p for p,v in zip(piv,u)) for j in free]
                basis = np.empty((len(t),m),np.uint16)
                basis[:,:len(R)] = R
                basis[:,len(R):] = graphs | (np.array(u,dtype=np.uint16)<<m)
                families[a%2].append(basis)
    W0,W1 = [np.vstack(v) for v in families]
    deg = prod(2**j+1 for j in range(1,m))
    assert len(W0)==len(W1)==deg
    W = np.vstack((W0,W1))
    bits = np.zeros((len(W),1<<(2*m-3)),np.uint8)
    for i in range(0,len(W),512):
        B = W[i:i+512]
        v = np.zeros((len(B),1),np.uint16)
        for k in range(m):
            v = np.concatenate((v,v^B[:,k:k+1]),axis=1)
        np.bitwise_or.at(bits,(i+np.arange(len(B))[:,None],v>>3),
                         (1<<(v&7)).astype(np.uint8))
    return W,bits,deg

for m in (4,5,6):
    W,bits,deg = spaces(m)
    allidx = np.arange(len(W))
    O = order(m,0)
    G = O//2
    hist = Counter()
    masses = Counter()
    incidences = 0
    for pieces,c in classes(m):
        g = hyperbolic_table(m,pieces)
        assert O%c==0
        ix = allidx
        for k in range(m):
            w = g[W[ix,k]]
            ix = ix[(bits[ix,w>>3] & (1<<(w&7)))!=0]
            if not len(ix):
                break
        n0 = int(np.count_nonzero(ix<deg))
        n1 = len(ix)-n0
        b = int(n0==0)+int(n1==0)
        hist[b,c] += 1
        masses[b] += O//c
        incidences += (n0+n1)*(O//c)
    assert sum(masses.values())==G and incidences==2*G
    D = masses[2]+masses[1]//2
    print("m,degree,|G|,D,delta,325D-89|G|:",m,deg,G,D,Fraction(D,G),325*D-89*G)
    for b in range(3):
        print("b, mass, (full-O centralizer order, number of classes):",
              b,masses[b],sorted((c,k) for (v,c),k in hist.items() if v==b))
    print("incidences:",incidences,flush=True)
```
