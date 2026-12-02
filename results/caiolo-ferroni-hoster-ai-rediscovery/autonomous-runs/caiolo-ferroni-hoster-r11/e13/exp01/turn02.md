```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
from time import monotonic
import sympy as sp

N = 9
base = 1 << 144
m = base + 2
xshift = 144*(N+1)
T = sp.Symbol("t")
Y = sp.Symbol("y")
start = monotonic()

def subcounts(v):
    return product(*(range(i+1) for i in v))

def minus(v,w):
    return tuple(i-j for i,j in zip(v,w))

def choose(v,w):
    return prod(comb(i,j) for i,j in zip(v,w))

compress = []
verts = []
for s in range(1 << N):
    inds = [i for i in range(N) if s >> i & 1]
    verts.append(inds)
    compress.append([sum(1 << j for j,i in enumerate(inds) if a >> i & 1)
                     for a in range(1 << N)])

def induce(A,s):
    tab = compress[s]
    return tuple(tab[A[i]] for i in verts[s])

def conn(A):
    seen = 1
    front = 1
    while front:
        nei = 0
        for i in verts[front]:
            nei |= A[i]
        front = nei & ~seen
        seen |= front
    return seen == (1 << len(A))-1

def add(out, p, a):
    out[p] += a

def join(p,q):
    return tuple(sorted(p+q))

# Types store the distribution of proper lower flats by restriction type;
# two types with the same signature have identical chain enumerators.
D = {}
ranks = {}
typedict = {}

def intern(r, proper):
    key = (r,tuple(sorted(proper.items())))
    if key not in typedict:
        i = len(typedict)+1
        typedict[key] = i
        ranks[i] = r
        D[i] = dict(proper)
        D[i][(i,)] = 1
    return typedict[key]

@cache
def graphic(A):
    n = len(A)
    if n <= 1:
        return (), {():1}
    S = (1 << n)-1
    d = defaultdict(int)
    for s in range(1,S,2):
        a = graphic(induce(A,s))[0]
        if a is not None:
            for p,k in graphic(induce(A,S^s))[1].items():
                d[join(a,p)] += k
    if not conn(A):
        return None, dict(d)
    i = intern(n-1,d)
    return (i,),D[i]

@cache
def phase_parts(v):
    # Orbits of equality partitions under permutations within vertex types.
    if not any(v):
        return (((),1),)
    j = next(i for i,a in enumerate(v) if a)
    w = list(v)
    w[j] -= 1
    d = defaultdict(int)
    unit = tuple(int(i==j) for i in range(len(v)))
    for p,k in phase_parts(tuple(w)):
        d[tuple(sorted(p+(unit,)))] += k
        for i,b in enumerate(p):
            enlarged = tuple(a+e for a,e in zip(b,unit))
            d[tuple(sorted(p[:i]+(enlarged,)+p[i+1:]))] += k
    assert sum(d.values()) > 0
    return tuple(d.items())

fall = [0,1]
for k in range(2,N+1):
    fall.append(fall[-1]*(m-k+1))

@cache
def rank(p):
    return sum(ranks[i] for i in p)

def times_geom(s,d):
    return sum(s << (xshift*j) for j in range(d+1))

@cache
def sums(p):
    r = rank(p)
    out = [0]*r
    if len(p)==1:
        dist = D[p[0]]
    else:
        dist = {():1}
        for i in p:
            dd = defaultdict(int)
            for a,k in dist.items():
                for b,w in D[i].items():
                    dd[join(a,b)] += k*w
            dist = dd
    for a,k in dist.items():
        if a != p:
            out[rank(a)] += k*V(a)
    return tuple(out)

@cache
def V(p):
    if not p:
        return 1
    r = rank(p)
    return sum((-1)**(r-j+1)*times_geom(s,r-j) for j,s in enumerate(sums(p)))

def unpack(H,n):
    rows = []
    for i in range(n):
        row = []
        for j in range(N+1):
            H,v = divmod(H+base//2,base)
            row.append(v-base//2)
        assert not any(row[n:])
        rows.append(row[:n])
    assert H == 0 and rows == rows[::-1]
    G = []
    for i in range((n+1)//2):
        G.append(tuple(rows[i][k] - sum(comb(n-1-2*j,i-j)*a[k]
                                         for j,a in enumerate(G)) for k in range(n)))
    return tuple(G)

def family(C):
    ktypes = len(C)
    @cache
    def decorated(v):
        n = sum(v)
        if n == 1:
            return {():1}
        active = tuple(a if any(C[i][j]==1 and v[j]>(i==j) for j in range(ktypes))
                       else 0 for i,a in enumerate(v))
        free = minus(v,active)
        res = defaultdict(int)
        for blocks,mult in phase_parts(active):
            nodes = [(i,j) for j,b in enumerate(blocks) for i,a in enumerate(b) for _ in range(a)]
            nodes += [(i,-1) for i,a in enumerate(free) for _ in range(a)]
            A = [0]*n
            for u,(i,h) in enumerate(nodes):
                for w in range(u):
                    j,l = nodes[w]
                    if C[i][j]==2 or (C[i][j]==1 and h==l):
                        A[u] |= 1 << w
                        A[w] |= 1 << u
            p = graphic(tuple(A))[0]
            if p is not None:
                wt = fall[len(blocks)]*m**sum(free) if blocks else m**(n-1)
                res[p] += mult*wt
        return dict(res)
    @cache
    def parts(v):
        if not any(v):
            return {():1}
        d = defaultdict(int)
        j = next(i for i,a in enumerate(v) if a)
        for w in subcounts(v):
            if not w[j]:
                continue
            c = choose(v,w)*w[j]//v[j]
            for a,u in decorated(w).items():
                for b,k in parts(minus(v,w)).items():
                    d[join(a,b)] += c*u*k
        return dict(d)
    @cache
    def zero(v):
        n = sum(v)
        d = defaultdict(int,parts(v))
        for w in subcounts(v):
            if not any(w) or w == v:
                continue
            i = zero(w)
            c = choose(v,w)
            for p,k in parts(minus(v,w)).items():
                d[join((i,),p)] += c*k
        return intern(n,d)
    def compute(v):
        n = sum(v)
        p = (zero(v),)
        H = sum((-1)**(n-j+1)*times_geom(s,n-j-1) for j,s in enumerate(sums(p)))
        return unpack(H,n)
    return compute

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        if v:
            for j,w in enumerate(b):
                c[i+j] += v*w
    return c

def lin(*args):
    return [sum(c*a[i] for c,a in args) for i in range(len(args[0][1]))]

def disc4(G):
    a,b,c,d,e = G
    I = lin((12,mul(a,e)),(-3,mul(b,d)),(1,mul(c,c)))
    J = lin((72,mul(mul(a,c),e)),(9,mul(mul(b,c),d)),(-27,mul(a,mul(d,d))),
            (-27,mul(e,mul(b,b))),(-2,mul(c,mul(c,c))))
    q = lin((4,mul(mul(I,I),I)),(-1,mul(J,J)))
    assert all(v%27==0 for v in q)
    return tuple(v//27 for v in q)

def mu2(C,v):
    # Independent constant-term check. Partition a proper coloring of the
    # arrangement by its orbits modulo {+1,-1}; evaluate the count at q=0.
    ans = 0
    for blocks,h in phase_parts(v):
        num = h
        for b in blocks:
            types = [i for i,a in enumerate(b) for _ in range(a)]
            A = [0]*len(types)
            for i,t in enumerate(types):
                for j,u in enumerate(types[:i]):
                    if C[t][u] == 2:
                        num = 0
                        break
                    if C[t][u] == 1:
                        A[i] |= 1 << j
                        A[j] |= 1 << i
                if not num:
                    break
            if not num:
                break
            colors = {}
            components = 0
            for i in range(len(A)):
                if i not in colors:
                    components += 1
                    colors[i] = 0
                    stack = [i]
                    while stack:
                        j = stack.pop()
                        for k in verts[A[j]]:
                            if k not in colors:
                                colors[k] = 1-colors[j]
                                stack.append(k)
                            elif colors[j]==colors[k]:
                                num = 0
            num *= 2**(components-1)
        k = len(blocks)
        ans += (-1)**k*prod(1+2*j for j in range(k))*num
    return (-1)**sum(v)*ans

def at(a,t):
    v = 0
    for w in reversed(a):
        v = t*v+w
    return v

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),Y)
    return P.count_roots(-sp.oo,0)

seen = set()
hist = Counter()
fail = []
exception = []
Dmin = None
gmin = None
checks = 0
# A-only, intersection, B-only. Full A clique, unit-gain B clique,
# no A-only to B-only edges. Vary treatment of edges within intersection.
for middle in (2,1,0):
    C = ((2,2,0),(2,middle,1),(0,1,1))
    compute = family(C)
    count = 0
    for a in range(1,8):
        for b in range(1,9-a):
            c = 9-a-b
            if a+b<3 or b+c<3 or (b==1 and middle!=2):
                continue
            v = (a,b,c)
            G = compute(v)
            g = tuple(p[0] for p in G)
            assert g[0] == mu2(C,v)
            checks += 1
            count += 1
            if G in seen:
                continue
            seen.add(G)
            d = disc4(G)
            assert d[0] == sp.discriminant(sum(u*Y**i for i,u in enumerate(g)),Y)
            nr = sturm(g)
            hist[(nr,max(i for i,x in enumerate(d) if x))] += 1
            if nr != 4:
                fail.append((middle,v,2,g,d[0],nr))
            if min(d)<0 or d[0]<=0 or min(min(p) for p in G)<0 or min(g)<=0:
                exception.append((middle,v,G,d))
            if Dmin is None or d[0]<Dmin[0]:
                Dmin = (d[0],middle,v,g)
            q = min(x for x in d if x>0)
            gmin = q if gmin is None else min(gmin,q)
            if v==(3,3,3):
                print("balanced case",middle,"Gamma(2)",g,"disc",d[0],"Sturm",nr,flush=True)
    print("intersection color",middle,"layouts",count,"elapsed seconds",int(monotonic()-start),flush=True)

print("layouts",checks,"distinct quartics",len(seen),"Sturm/discriminant degree histogram",sorted(hist.items()))
print("least D at m=2",Dmin,"least positive t coefficient of D",gmin)
print("symbolic sign exceptions",len(exception),"Sturm failures at m=2",fail)
for middle,v,G,d in exception:
    cuts = {0}
    for coeff in (d,G[-1],G[0]):
        P = sp.Poly.from_list(list(reversed(coeff)),T)
        if not P.is_zero:
            for (l,h),_ in P.intervals(inf=0,eps=sp.Rational(1,4)):
                cuts.update(max(0,int(j)+k) for j in (l,h) for k in (-1,0,1,2))
    for t in sorted(cuts):
        g = tuple(at(p,t) for p in G)
        if sturm(g) != 4:
            print("exceptional parameter",middle,v,t+2,g,"discriminant",at(d,t),flush=True)
```
