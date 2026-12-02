```python
from itertools import product, chain
from collections import Counter
from math import lcm, comb
from time import monotonic
import numpy as np
import sympy as sp

def field(k):
    mod = {2: 0b111, 4: 0b10011, 6: 0b1000011}[k]
    n = 1 << k
    m = np.empty((n,n), dtype=np.uint8)
    for i in range(n):
        for j in range(n):
            x,y,z = i,j,0
            while y:
                if y & 1: z ^= x
                y >>= 1
                x <<= 1
                if x & n: x ^= mod
            m[i,j] = z
    inv = np.zeros(n, dtype=np.uint8)
    for i in range(1,n):
        (inv[i],) = np.flatnonzero(m[i] == 1)
    return m,inv

def points(h,b,m):
    c = 6-h
    p = set(product(range(2),repeat=c)) - {(0,)*c}
    for deg,start in [(2,0),(b,c-3)]:
        sub = [v for v in range(len(m))
               if frob(v,deg,m) == v]
        assert len(sub) == 1 << deg
        for j in range(3):
            for tail in product(sub,repeat=2-j):
                p.add((0,)*start + (0,)*j + (1,) + tail + (0,)*(c-start-3))
    return sorted(p)

def frob(v,n,m):
    for _ in range(n): v = int(m[v,v])
    return v

# A flat is its bitset of ground points. Distinct nonzero projective
# directions after quotienting by the flat are exactly its upper covers.
def lattice(P,m,inv):
    r = len(P[0])
    ids = [{} for _ in range(r+1)]
    covers = [[] for _ in ids]
    ids[0][0] = 0
    covers[0].append([])
    def visit(d,F,i,v,blocks):
        for j,g in enumerate(blocks):
            B = F | g
            idx = ids[d+1].get(B)
            if idx is not None:
                covers[d+1][idx].append(i)
                continue
            idx = len(ids[d+1])
            ids[d+1][B] = idx
            covers[d+1].append([i])
            if d+1 == r-1: continue
            pivot = int(np.flatnonzero(v[j])[0])
            assert v[j,pivot] == 1
            u = np.delete(v ^ m[v[:,pivot,None],v[j]],pivot,axis=1)
            first = u[np.arange(len(u)), np.argmax(u != 0,axis=1)]
            u = m[u,inv[first,None]]
            powers = (len(m)**np.arange(u.shape[1],dtype=np.uint64)).astype(np.uint32)
            labels = (u @ powers).tolist()
            groups,rows,merged = {},[],[]
            for k,label in enumerate(labels):
                if not label: continue
                z = groups.get(label)
                if z is None:
                    groups[label] = len(rows)
                    rows.append(k)
                    merged.append(blocks[k])
                else:
                    merged[z] |= blocks[k]
            visit(d+1,B,idx,u[rows],merged)
    visit(0,0,0,np.array(P,dtype=np.uint8),[1<<i for i in range(len(P))])
    ids[r][(1<<len(P))-1] = 0
    covers[r].append(list(range(len(ids[r-1]))))
    return ids,covers

def lower(d,i,ids,covers):
    if d == len(ids)-1:
        for j in range(d): yield j,range(len(ids[j]))
    elif d:
        S = covers[d][i]
        for j in reversed(range(d)):
            yield j,S
            if j: S = set(chain.from_iterable(covers[j][a] for a in S))

def compress(P,ids,covers):
    rat = sum(1<<i for i,v in enumerate(P) if max(v)<=1)
    table,types,lookup = [],[],{}
    for d,level in enumerate(ids):
        out = []
        for F,i in level.items():
            n = (F & rat).bit_count()+1
            e = n.bit_length()-1
            assert n == 1<<e
            hist = Counter()
            for j,S in lower(d,i,ids,covers):
                hist.update(types[j][a] for a in S)
            key = d,e,tuple(sorted(hist.items()))
            if key not in lookup:
                lookup[key] = len(table)
                table.append(key)
            assert i == len(out)
            out.append(lookup[key])
        types.append(out)
    return table,types

def validate_lifts(P,m,inv,core,cc,tab,typ):
    c = len(P[0])
    # Smallest nontrivial lift: one outside dimension.
    full = [v+(0,) for v in P] + [v+(1,) for v in product(range(2),repeat=c)]
    ids,covers = lattice(full,m,inv)
    mask = (1<<len(P))-1
    cm = [list(row) for row in core]
    loc = {F:(d,i) for d,row in enumerate(core) for F,i in row.items()}
    coords = [[(F&mask, d-loc[F&mask][0]) for F in row] for d,row in enumerate(ids)]
    flags = []
    pairs = 0
    for d,row in enumerate(ids):
        fs = []
        for F,i in row.items():
            D,s = coords[d][i]
            k,z = loc[D]
            e = tab[typ[k][z]][1]
            obs = Counter({(D,s):1})
            f = Counter({0:1})
            for j,S in lower(d,i,ids,covers):
                obs.update(coords[j][a] for a in S)
                if j:
                    bit = 1<<(j-1)
                    for a in S:
                        for bits,n in flags[j][a].items():
                            f[bits|bit] += n
            expected = {}
            for j,S in chain([(k,[z])],lower(k,z,core,cc)):
                for a in S:
                    E = cm[j][a]
                    for t in range(s+1):
                        expected[E,t] = 1 << (t*(e-tab[typ[j][a]][1]))
            assert obs == expected, (F,obs,expected)
            pairs += sum(obs.values())
            fs.append(f)
        flags.append(fs)
    r = c+1
    f = flags[-1][0]
    h = [f[i] for i in range(1<<(r-1))]
    for j in range(r-1):
        for i in range(len(h)):
            if (i>>j)&1: h[i] -= h[i^(1<<j)]
    g = [0]*((r-1)//2+1)
    for S in range(1<<(r-2)):
        if not (S & (S<<1)):
            g[S.bit_count()] += h[(len(h)-1)^S]
    print("DIRECT",len(full),"points; flats",list(map(len,ids)),
          "comparable pairs",pairs,"all multiplicities match; flag gamma",g,flush=True)
    return g

gauss = [[1]]
for n in range(1,31):
    p = gauss[-1]
    gauss.append([1]+[p[t-1]+(1<<t)*p[t] for t in range(1,n)]+[1])

def polys(table,c):
    # Kronecker substitution. Each coefficient of Q^{-1} and H* is
    # bounded by 2^30 times the number of maximal chains (Theorem 4.9),
    # and there are at most (2^30+300)^30 such chains.
    shift = 1024
    B = 1<<shift
    A = []
    result = {}
    for i,(k,e,row) in enumerate(table):
        vals = []
        A.append(vals)
        for s in range(31-c):
            r = k+s
            if r == 0:
                vals.append(1)
                continue
            # Aggregate the signed sums for Q_d and Z_d by child rank.
            v = [0]*r
            for j,mult in chain(row,[(i,1)]):
                kj,ej,_ = table[j]
                for t in range(s+1-(i==j)):
                    v[kj+t] += ((mult*gauss[s][t]*A[j][t]) << ((e-ej)*t))
            L = R = 0
            for j,w in enumerate(v):
                if (r-j)&1: w = -w
                L += w
                R += w << (shift*(r-j))
            H,rem = divmod(L-R,B-1)
            assert not rem
            vals.append(H-R)
            if i == len(table)-1 and r >= 5:
                h = [(H>>(shift*j))&(B-1) for j in range(r)]
                assert H>>(shift*r) == 0 and h == h[::-1]
                g = []
                for j in range((r-1)//2+1):
                    g.append(h[j]-sum(a*comb(r-1-2*u,j-u) for u,a in enumerate(g)))
                result[r] = g
    return result

X = sp.Symbol('t')
def variations(seq):
    s = [1 if a>0 else -1 for a in seq if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(g):
    p = sp.Poly.from_list(g[::-1],X,domain=sp.ZZ).primitive()[1]
    seq = [p,p.diff().primitive()[1]]
    while True:
        a,b = seq[-2:]
        rem = -a.prem(b if b.LC()>0 else -b)
        if rem.is_zero: break
        seq.append(rem.primitive()[1])
    V = (variations([a.LC()*(-1)**a.degree() for a in seq]),
         variations([a.TC() for a in seq]),variations([a.LC() for a in seq]))
    return seq[-1].degree(),V

for b,h in [(2,2),(2,1),(3,2),(4,2),(3,1),(4,1)]:
    start = monotonic()
    c = 6-h
    m,inv = field(lcm(2,b))
    P = points(h,b,m)
    print("START (a,b,h,c) =", (2,b,h,c), "core points",len(P),flush=True)
    ids,covers = lattice(P,m,inv)
    print("core rank counts",list(map(len,ids)),flush=True)
    tab,types = compress(P,ids,covers)
    direct = validate_lifts(P,m,inv,ids,covers,tab,types) if (b,h)==(2,2) else None
    gs = polys(tab,c)
    if direct is not None: assert gs[5] == direct
    passed = []
    for r,g in gs.items():
        gcddeg,V = sturm(g)
        if not (g[0]>0 and g[-1]>0 and gcddeg==0 and V==((r-1)//2,0,0)):
            print("INVESTIGATE",b,h,r,g,"gcd degree",gcddeg,"variations",V,flush=True)
        else: passed.append(r)
    print("DONE",b,h,"types",len(tab),"ranks with r-1 distinct negative roots",passed,
          "gamma[7]",gs[7],"seconds",round(monotonic()-start,2),flush=True)
    del ids,covers,types,tab,gs
```
