```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
import random
from sympy.combinatorics import Permutation, PermutationGroup

# Higman-Sims graph: infinity, 22 letters, and the 77 hexads of W22.
def mask(xs):
    return sum(1 << i for i in xs)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
poly = mask([11,9,7,6,5,1,0])
code = {0}
for i in range(12):
    b = (poly << i) | (1 << 23)
    code |= {x ^ b for x in code}
octads = [x for x in code if x.bit_count()==8]
letters = (1 << 22)-1
blocks = sorted(x & letters for x in octads if x >> 22 == 3)
assert len(blocks)==77
adj = [0]*100
def edge(i,j):
    adj[i] |= 1 << j
    adj[j] |= 1 << i
for i in range(22):
    edge(0,1+i)
for j,B in enumerate(blocks):
    for i in bits(B):
        edge(1+i,23+j)
    for k in range(j):
        if not B & blocks[k]:
            edge(23+k,23+j)
assert all(x.bit_count()==22 for x in adj)
assert all((adj[i]&adj[j]).bit_count()==(0 if (adj[i]>>j)&1 else 6)
           for i,j in combinations(range(100),2))

rng = random.Random(8900325)
I,pad = bytes(range(100)),bytes(156)
def mul(p,q):
    return q.translate(p+pad)
def inv(p):
    q = bytearray(100)
    for i,j in enumerate(p):
        q[j] = i
    return bytes(q)
def move(p,x):
    return mask(p[i] for i in bits(x))
def power(p,k):
    q = I
    while k:
        if k&1:
            q = mul(p,q)
        p = mul(p,p)
        k //= 2
    return q
def pg(gs):
    return PermutationGroup([Permutation(list(g)) for g in gs])

# Individualization/refinement finds automorphisms of the actual graph;
# group membership never rests on a guessed permutation or random frequency.
allpts = (1 << 100)-1
def automorphism():
    def search(A,B):
        while True:
            changed = False
            for u,v in zip(A,B):
                aa,bb = [],[]
                for a,b in zip(A,B):
                    if a.bit_count()==1:
                        aa.append(a)
                        bb.append(b)
                        continue
                    da,db = defaultdict(int),defaultdict(int)
                    for i in bits(a):
                        da[(adj[i]&u).bit_count()] |= 1 << i
                    for i in bits(b):
                        db[(adj[i]&v).bit_count()] |= 1 << i
                    if da.keys()!=db.keys() or any(da[k].bit_count()!=db[k].bit_count()
                                                   for k in da):
                        return None
                    for k in sorted(da):
                        aa.append(da[k])
                        bb.append(db[k])
                if len(aa)>len(A):
                    A,B,changed = aa,bb,True
                    break
            if not changed:
                break
        if len(A)==100:
            p = bytearray(100)
            for a,b in zip(A,B):
                p[a.bit_length()-1] = b.bit_length()-1
            p = bytes(p)
            return p if all(move(p,x)==adj[p[i]] for i,x in enumerate(adj)) else None
        j = min((i for i,a in enumerate(A) if a.bit_count()>1),
                key=lambda i:A[i].bit_count())
        a = A[j] & -A[j]
        candidates = list(bits(B[j]))
        rng.shuffle(candidates)
        for k in candidates:
            b = 1 << k
            p = search(A[:j]+[a,A[j]^a]+A[j+1:], B[:j]+[b,B[j]^b]+B[j+1:])
            if p is not None:
                return p
        return None
    t = 1 << rng.randrange(100)
    return search([1,allpts^1],[t,allpts^t])

N = 44352000
gens = []
for _ in range(16):
    a,b = automorphism(),automorphism()
    assert a is not None and b is not None
    gens.append(mul(inv(a),mul(inv(b),mul(a,b))))
    G = pg(gens)
    if int(G.order())==N:
        break
assert G.order()==N  # Aut(graph)' = HS
print("HS graph group order",N,flush=True)

def cycles(p):
    seen = set()
    out = []
    for i in range(100):
        if i not in seen:
            c,j = [],i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = p[j]
            out.append(c)
    return sorted(out,key=lambda c:-len(c))
def shape(p):
    return tuple(map(len,cycles(p)))
def centralizer_generators(C):
    if len(C)==1:
        return []
    keep,K = [],None
    for p in C:
        if p==I:
            continue
        a = Permutation(list(p))
        if K is None or not K.contains(a):
            keep.append(p)
            K = pg(keep)
            if int(K.order())==len(C):
                return keep
    raise AssertionError("incomplete centralizer")

class Transport:
    def __init__(self,g):
        self.g = g
        cs = cycles(g)
        self.d = lcm(*(len(c) for c in cs))
        seq = sum(cs,[])[:8]
        base,strong = G.schreier_sims_incremental(base=seq)
        active = [bytes(h(i) for i in range(100)) for h in strong if not h.is_Identity]
        sources = {}
        self.levels = []
        for i in base:
            if not active:
                break
            trans,queue = {i:I},[i]
            for j in queue:
                for s in active:
                    k = s[j]
                    if k not in trans:
                        trans[k] = mul(s,trans[j])
                        queue.append(k)
            c = next(c for c in cs if i in c)
            anchor = sources.get(c[0])
            off = 0 if anchor is None else (c.index(i)-c.index(anchor))%len(c)
            self.levels.append((i,len(c),anchor,off,list(trans.items())))
            sources.setdefault(c[0],i)
            active = [s for s in active if s[i]==i]
        assert not active and prod(len(row[-1]) for row in self.levels)==N
    def solutions(self,h):
        lens = {i:len(c) for c in cycles(h) for i in c}
        shifts = {off:power(h,off) for _,_,anchor,off,_ in self.levels if anchor is not None}
        def walk(j,p):
            if j==len(self.levels):
                if mul(p,self.g)==mul(h,p):
                    yield p
                return
            i,d,a,k,trans = self.levels[j]
            forced = None if a is None else shifts[k][p[a]]
            for v,t in trans:
                w = p[v]
                if lens[w]==d and (forced is None or w==forced):
                    yield from walk(j+1,mul(p,t))
        return walk(0,I)

# Store several candidates per shape because distinct rational classes can
# have the same 100-point cycle lengths. The final mass identity is the
# completeness certificate, irrespective of how representatives were found.
pool = defaultdict(list)
pool[shape(I)].append(I)
steps = gens+[inv(s) for s in gens]
p = I
for j in range(9000):
    p = mul(rng.choice(steps),p)
    if j%3:
        continue
    s = shape(p)
    d = lcm(*s)
    for k in range(1,d+1):
        if d%k:
            continue
        h = power(p,k)
        sh = shape(h)
        if len(pool[sh])<32 and h not in pool[sh]:
            pool[sh].append(h)
table = [(I,1,1,gens)]
found = defaultdict(list)
mass = 1
def add_class(g,sh):
    global mass
    t = Transport(g)
    C = list(t.solutions(g))
    cz = len(C)
    assert cz and N%cz==0
    units = [k for k in range(1,t.d) if gcd(k,t.d)==1]
    realized = [k for k in units if next(t.solutions(power(g,k)),None) is not None]
    m,rem = divmod(len(units),len(realized))
    assert not rem
    quot = set(units)
    exps = []
    while quot:
        k = min(quot)
        exps.append(k)
        quot -= {(k*x)%t.d for x in realized}
    assert len(exps)==m
    found[sh].append((t,exps))
    table.append((g,N//cz,m,centralizer_generators(C)))
    mass += m*(N//cz)
    assert mass<=N
for sh,ls in sorted(pool.items(),key=lambda z:lcm(*z[0])):
    if lcm(*sh)>1:
        add_class(ls[0],sh)
print("HS mass after one representative per cycle shape:",mass,"of",N,flush=True)
for j in range(1,32):
    if mass==N:
        break
    for sh,ls in pool.items():
        if j>=len(ls) or lcm(*sh)==1:
            continue
        h = ls[j]
        if all(next(t.solutions(power(h,k)),None) is None
               for t,exps in found[sh] for k in exps):
            add_class(h,sh)
assert mass==N
ambient = defaultdict(list)
for h,sz,m,_ in table:
    ambient[lcm(*shape(h))].extend([sz]*m)
print("HS complete ordinary class sizes by order:",
      sorted((d,sorted(v)) for d,v in ambient.items()),flush=True)
def sieve(counts):
    return sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in ambient.items())

# The sign vectors of eigenvalue -8 below give the Hoffman-Singleton
# 50-vertex induced subgraphs. For signs + at infinity and on the seven
# neighbor letters S, the sign at hexad B is 2-|S intersect B|.
halves = set()
for x in octads:
    if x>>22 not in (1,2):
        continue
    S = x&letters
    intersections = [(S&B).bit_count() for B in blocks]
    assert set(intersections)<={1,3}
    z = 1|(S<<1)|mask(23+j for j,k in enumerate(intersections) if k==1)
    assert z.bit_count()==50
    assert all((u&z).bit_count()==(7 if (z>>i)&1 else 15) for i,u in enumerate(adj))
    halves.update((z,allpts^z))
assert len(halves)==704

@lru_cache(maxsize=256)
def mapper(p):
    cols = [[move(p,x << (8*j)) for x in range(256 if j<12 else 16)]
            for j in range(13)]
    def f(x):
        y = 0
        while x:
            t = x&-x
            j = (t.bit_length()-1)//8
            shift = 8*j
            v = (x>>shift)&255
            y |= cols[j][v]
            x ^= v<<shift
        return y
    return f
def orbit(seed,gs):
    q,seen = [seed],{seed}
    funcs = list(map(mapper,gs))
    for z in q:
        for f in funcs:
            y = f(z)
            if y not in seen:
                seen.add(y)
                q.append(y)
    return seen

for name,family in [
    ("vertices",{1<<i for i in range(100)}),
    ("Hoffman-Singleton halves",halves),
    ("edges",{(1<<i)|(1<<j) for i,j in combinations(range(100),2) if adj[i]>>j&1}),
    ("nonedges",{(1<<i)|(1<<j) for i,j in combinations(range(100),2) if not adj[i]>>j&1}),
]:
    left = set(family)
    while left:
        seed = min(left)
        om = orbit(seed,gens)
        assert om<=left
        left -= om
        counts = Counter()
        D,incidence,miss = 0,0,[]
        for g,sz,m,cgens in table:
            d = lcm(*shape(g))
            f = mapper(g)
            fixed = {z for z in om if f(z)==z}
            incidence += len(fixed)*m*sz
            if not fixed:
                D += sz*m
                miss.append((g.hex(),d,sz,m))
            while fixed:
                part = orbit(next(iter(fixed)),cgens)
                assert part<=fixed
                fixed-=part
                counts[d]+=m
        L = sieve(counts)
        assert incidence==N and L<=D
        print("HS",name,"seed",hex(seed),"degree",len(om),"|H|",N//len(om),
              "sieve L",L,"D",D,"delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
        if 325*D<89*N:
            print("STRICT HIT missed (rep hex,order,size,multiplicity)",miss,flush=True)

for size in (40320,11520,10752,7920,7680,2880,1200):
    assert N%size==0
    L = sum(sum(v) for d,v in ambient.items() if size%d)
    print("HS any subgroup of order",size,"index",N//size,
          "order-divisibility lower",Fraction(L,N),"325L-89|G|",325*L-89*N,
          "EXCLUDED" if 325*L>=89*N else "NOT EXCLUDED BY DIVISIBILITY")
```
