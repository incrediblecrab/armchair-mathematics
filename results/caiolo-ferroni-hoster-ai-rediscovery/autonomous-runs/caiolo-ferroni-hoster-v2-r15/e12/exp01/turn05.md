```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb
import signal
import time
import sympy as sp

start = time.monotonic()
R = 11
# In the A^{-1}V chain expansion the absolute coefficient sum is bounded
# by 2^r subchains per maximal chain, m^r maximal chains at g=1, and
# product(d+1) <= 2^r. Each unphased chain carries a single g monomial.
W = ((4*comb(R+1, 2))**R).bit_length()+3
X = 1 << W
stride = W*(R+1)
gain = 1 << stride
t = sp.Symbol("t")

def graph(edges):
    m = 0
    for i, j in edges:
        i, j = sorted((i, j))
        m |= 1 << (j*(j-1)//2+i)
    return m

@cache
def adj(n, m):
    return tuple(sum(1 << j for j in range(n) if i != j and
                     m >> (max(i,j)*(max(i,j)-1)//2+min(i,j)) & 1)
                 for i in range(n))

@cache
def canon(n, m):
    if not m or m == (1 << comb(n,2))-1:
        return m
    a = adj(n,m)
    def twin(i,j):
        return not ((a[i]^a[j]) & ~((1 << i)|(1 << j)))
    def search(cells):
        while True:
            masks = [sum(1 << v for v in cell) for cell in cells]
            nxt = []
            for cell in cells:
                bins = {}
                for v in cell:
                    key = tuple((a[v]&s).bit_count() for s in masks)
                    bins.setdefault(key, []).append(v)
                nxt.extend(bins[k] for k in sorted(bins))
            if len(nxt) == len(cells):
                break
            cells = nxt
        for p, cell in enumerate(cells):
            if all(twin(cell[0],v) for v in cell[1:]):
                continue
            reps = []
            for v in cell:
                if not any(twin(v,u) for u in reps):
                    reps.append(v)
            return min(search(cells[:p]+[[v],[u for u in cell if u != v]]+cells[p+1:])
                       for v in reps)
        order = sum(cells,[])
        return graph((i,j) for j in range(n) for i in range(j)
                     if a[order[i]] >> order[j] & 1)
    return search([list(range(n))])

# Independent route: invert the actual reduced sign-twisted reversed
# characteristic kernel, never using A^{-1}V to compute its entries.
# For F=(Z;B_1,...,B_k), M|F is the direct sum of the gain matroid
# on Z and the ordinary connected graphic matroids on the B_i.
# If P_S is the chromatic polynomial of G[S], the characteristic factors
# are g^|Z| P_Z((y-1)/g) and P_B(y)/y, respectively.
# The zero-set identity follows from inclusion-exclusion (or colorings
# over fields of order q=1 mod g, with (q-1)/g free phase orbits).
Zfall = [1]
Bfall = [1]
for j in range(R):
    Zfall.append(Zfall[-1]*(1-X-j*gain*X))
    Bfall.append(Bfall[-1]*(1-j*X))

@cache
def direct(n,m):
    if n == 0:
        return 1
    a = adj(n,m)
    full = (1 << n)-1
    N = [0]*(full+1)
    connected = [False]*(full+1)
    independent = [False]*(full+1)
    independent[0] = True
    chrom = [[1]]
    Zrev, Brev = [1], [1]
    for s in range(1,full+1):
        bit = s & -s
        u = bit.bit_length()-1
        rest = s^bit
        N[s] = N[rest] | a[u]
        independent[s] = independent[rest] and not (a[u]&rest)
        reach = bit
        while reach != (v := reach | (N[reach]&s)):
            reach = v
        connected[s] = reach == s
        h = s.bit_count()
        counts = [0]*(h+1)
        subset = rest
        while True:
            block = subset | bit
            if independent[block]:
                for j,v in enumerate(chrom[s^block]):
                    counts[j+1] += v
            if not subset:
                break
            subset = (subset-1)&rest
        chrom.append(counts)  # coefficients of the falling-factorial basis
        Zrev.append(sum((v*Zfall[j]) << ((stride+W)*(h-j))
                        for j,v in enumerate(counts) if v))
        Brev.append(sum((v*Bfall[j]) << (W*(h-j))
                        for j,v in enumerate(counts) if v))

    options = [[] for _ in range(full+1)]
    for s in range(1,full+1):
        b = s & -s
        rest = s^b
        sub = rest
        while True:
            v = sub|b
            if connected[v]:
                options[s].append((s^v,v,N[v],Brev[v]))
            if not sub:
                break
            sub = (sub-1)&rest

    raw = defaultdict(int)
    blocks = []
    def visit(s,q,weight,nonzero_size):
        k = len(blocks)
        if not s:
            if k != n:
                raw[k,q] += weight << (stride*(nonzero_size-k))
            return
        offset = k*(k-1)//2
        for rest,block,neighbors,factor in options[s]:
            added = sum(1 << j for j,b in enumerate(blocks) if neighbors&b)
            blocks.append(block)
            visit(rest,q | (added << offset),weight if factor == 1 else weight*factor,
                  nonzero_size)
            blocks.pop()
    for z in range(full+1):
        visit(full^z,0,Zrev[z],n-z.bit_count())

    grouped = defaultdict(int)
    for (k,q),v in raw.items():
        grouped[k,canon(k,q)] += v
    result = 0
    for (k,q),v in grouped.items():
        reduced, rem = divmod((-1)**(n-k)*v, X-1)
        assert not rem
        result += reduced*direct(k,q)
    return result

def unpack(n,h):
    rows = [[0]*n for _ in range(n)]
    for j in range(n):
        for i in range(R+1):
            v = h & (X-1)
            if v >= X//2:
                v -= X
            h = (h-v) >> W
            if i < n:
                rows[i][j] = v
            else:
                assert not v
    assert h == 0 and rows == rows[::-1]
    return rows

def gamma(h):
    rows = []
    for i in range((len(h)-1)//2+1):
        row = h[i][:]
        for j,r in enumerate(rows):
            c = comb(len(h)-1-2*j,i-j)
            row = [a-c*b for a,b in zip(row,r)]
        rows.append(row)
    return rows

def ev(row,z):
    return sum(v*z**i for i,v in enumerate(row))

def sturm(row):
    p = sp.Poly.from_list(row[::-1],t,domain=sp.QQ)
    sq = p.sqf_part()
    chain = sq.sturm()
    def variations(vs):
        signs = [z > 0 for z in map(int,vs) if z]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    def sgn(v):
        return int(sp.sign(v))
    return (sq.degree(),
            variations([sgn(q.LC())*(-1)**q.degree() for q in chain]),
            variations([sgn(q.TC()) for q in chain]),
            variations([sgn(q.LC()) for q in chain]))

def cuts(rows):
    d = len(rows)-1
    grid = sorted({Fraction(-p,1 << i) for p in range(1,33) for i in range(21)})
    def positive(cs):
        return min(cs) >= 0 and max(cs) > 0
    if not positive(rows[0]) or not positive(rows[-1]):
        return None
    found = []
    for f in grid:
        p,q = f.numerator,f.denominator
        weights = [p**k*q**(d-k) for k in range(d+1)]
        sign = (-1)**(d-len(found)-1)
        if positive([sign*sum(v*w for v,w in zip(col,weights)) for col in zip(*rows)]):
            found.append(f)
            if len(found) == d-1:
                return list(map(str,found))
    return None

def matching(a,b):
    return graph(list(combinations(range(a),2))+list(combinations(range(a,a+b),2))+
                 [(i,a+i) for i in range(min(a,b))])

class TimeLimit(Exception):
    pass
def stop(sig,frame):
    raise TimeLimit
signal.signal(signal.SIGALRM,stop)
signal.alarm(262)

cases = [
    ("matching 4+5",9,matching(4,5)),
    ("overlap K6 along K3 with K6",9,
     graph(list(combinations(range(6),2))+list(combinations([0,1,2,6,7,8],2)))),
    ("K4,5 with a C5 inside the five",9,
     graph([(i,j) for i in range(4) for j in range(4,9)]+
           [(4+i,4+(i+1)%5) for i in range(5)])),
    ("matching 5+5",10,matching(5,5)),
    ("matching 5+6",11,matching(5,6))]
try:
    assert [sum(r) for r in unpack(4,direct(4,63))] == [24,154,154,24]
    for name,n,m in cases:
        h = unpack(n,direct(n,canon(n,m)))
        rows = gamma(h)
        H2 = [ev(r,2) for r in h]
        G2 = [ev(r,2) for r in rows]
        print(name, "g=2 H through middle",H2[:(n+1)//2],
              "H Sturm (sqf degree,V-,V0,V+)",sturm(H2),flush=True)
        print("gamma at 2",G2,"cuts valid for every real g>0",cuts(rows),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if name == "matching 4+5":
            assert G2 == [1913625,203015094,2006123040,3089526400,416505984]
            print("full matching 4+5 symbolic gamma; rows=t powers, columns=g powers",
                  rows,flush=True)
except TimeLimit:
    print("time limit reached during",name,"only preceding completed cases count",flush=True)
finally:
    signal.alarm(0)
print("direct inversion cache",direct.cache_info(),"seconds",round(time.monotonic()-start,1))
```
