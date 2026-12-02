```python
from functools import cache
from itertools import combinations
from collections import Counter
from math import comb, gcd, factorial
import time
import numpy as np
import networkx as nx

start = time.monotonic()
R = 9
ALL = [(1 << comb(n, 2))-1 for n in range(R+1)]

def graph(edges):
    m = 0
    for i, j in edges:
        if i > j:
            i, j = j, i
        m |= 1 << (j*(j-1)//2+i)
    return m

def adjacency(n, m):
    a = [0]*n
    for j in range(1, n):
        s = (m >> (j*(j-1)//2)) & ((1 << j)-1)
        a[j] |= s
        while s:
            b = s & -s
            a[b.bit_length()-1] |= 1 << j
            s ^= b
    return a

@cache
def canon(n, m):
    if not m or m == ALL[n]:
        return m
    if 2*m.bit_count() > comb(n, 2):
        return ALL[n] ^ canon(n, ALL[n] ^ m)
    a = adjacency(n, m)
    for i, v in enumerate(a):
        if not v or v.bit_count() == n-1:
            order = [j for j in range(n) if j != i]
            q = graph((u, w) for w in range(n-1) for u in range(w)
                      if a[order[w]] >> order[u] & 1)
            return canon(n-1, q) | (0 if not v else ALL[n] ^ ALL[n-1])
    def twin(i, j):
        return not ((a[i]^a[j]) & ~((1 << i)|(1 << j)))
    def search(cells):
        while True:
            masks = [sum(1 << v for v in c) for c in cells]
            nxt = []
            for c in cells:
                bins = {}
                for v in c:
                    key = tuple((a[v]&s).bit_count() for s in masks)
                    bins.setdefault(key, []).append(v)
                nxt.extend(bins[k] for k in sorted(bins))
            if len(nxt) == len(cells):
                break
            cells = nxt
        for p, c in enumerate(cells):
            if all(twin(c[0], i) for i in c[1:]):
                continue
            reps = []
            for i in c:
                if not any(twin(i, j) for j in reps):
                    reps.append(i)
            return min(search(cells[:p]+[[i], [j for j in c if i != j]]+cells[p+1:])
                       for i in reps)
        order = sum(cells, [])
        return graph((i, j) for j in range(n) for i in range(j)
                     if a[order[j]] >> order[i] & 1)
    return search([list(range(n))])

@cache
def patterns(n):
    rows = [[] for _ in range(n)]
    powers = [[] for _ in range(n)]
    blocks = []
    def visit(i, e):
        if i == n:
            k = len(blocks)
            if k < n:
                rows[k].append(tuple(blocks))
                powers[k].append(e)
            return
        visit(i+1, e)
        b = 1 << i
        for j in range(len(blocks)):
            blocks[j] ^= b
            visit(i+1, e+1)
            blocks[j] ^= b
        blocks.append(b)
        visit(i+1, e)
        blocks.pop()
    visit(0, 0)
    return [(np.asarray(row, dtype=np.int16).reshape(len(row), k),
             np.asarray(powers[k], dtype=np.int64))
            for k, row in enumerate(rows)]

# Kronecker packing of the exact bivariate recurrence. At g=1 the patterns
# embed as flats of the partition lattice on R+1 letters. The absolute
# coefficient sum in the chain expansion is bounded by the number of full
# flags times 2^R subchains per flag times 2^R for the gap polynomials.
B = 64
X = 1 << B
stride = B*(R+1)
assert factorial(R)*factorial(R+1)*2**R < X//2
S = [sum(X**i for i in range(d+1)) for d in range(R+1)]

@cache
def spread(n, k, q):
    return (-1)**(n-k+1)*S[n-k]*H(k, q)

@cache
def H(n, m):
    if n == 0:
        return 1
    a = adjacency(n, m)
    nbr = [0]*(1 << n)
    connected = [False]*(1 << n)
    for s in range(1, 1 << n):
        b = s & -s
        nbr[s] = nbr[s^b] | a[b.bit_length()-1]
        reach = b
        while True:
            v = reach | (nbr[reach] & s)
            if v == reach:
                break
            reach = v
        connected[s] = reach == s
    nbr = np.array(nbr, dtype=np.int16)
    connected = np.array(connected, dtype=bool)
    h = (-X)**n
    for k, (P, E) in enumerate(patterns(n)):
        ok = connected[P].all(axis=1)
        blocks, keys = P[ok], E[ok].copy()
        for j in range(1, k):
            neighbors = nbr[blocks[:, j]]
            for i in range(j):
                keys += ((neighbors & blocks[:, i]) != 0) * (1 << (4+j*(j-1)//2+i))
        vs, cs = np.unique(keys, return_counts=True)
        for v, c in zip(vs.tolist(), cs.tolist()):
            q, e = v >> 4, v & 15
            h += (c*spread(n, k, canon(k, q))) << (e*stride)
    return h

def unpack(n, v):
    rows = [[0]*n for _ in range(n)]
    for j in range(n):
        for i in range(R+1):
            c = v & (X-1)
            if c >= X//2:
                c -= X
            v = (v-c) >> B
            if i < n:
                rows[i][j] = c
            else:
                assert c == 0
    assert v == 0 and rows == rows[::-1]
    return rows

def gamma(n, m):
    h = unpack(n, H(n, m))
    rows = []
    for i in range((n-1)//2+1):
        row = h[i][:]
        for j, prev in enumerate(rows):
            w = comb(n-1-2*j, i-j)
            row = [v-w*u for v, u in zip(row, prev)]
        rows.append(row)
    return rows

def val(cs, t):
    v = 0
    for c in reversed(cs):
        v = v*t+c
    return v

def sturm(p):
    def trim(p):
        while p and not p[-1]:
            p.pop()
        return p
    p = trim(list(p))
    assert p
    seq = [p]
    q = [i*p[i] for i in range(1, len(p))]
    while q:
        seq.append(q)
        rem = p[:]
        while len(rem) >= len(q):
            a, b = rem[-1], q[-1]
            off = len(rem)-len(q)
            rem = [v*abs(b) for v in rem]
            for i, u in enumerate(q):
                rem[off+i] -= a*(1 if b > 0 else -1)*u
            trim(rem)
            if rem:
                div = gcd(*rem)
                rem = [v//div for v in rem]
        p, q = q, [-v for v in rem]
    def var(vs):
        signs = [v > 0 for v in vs if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (len(seq[0])-len(seq[-1]),
            var([p[-1]*(-1)**(len(p)-1) for p in seq]),
            var([p[0] for p in seq]), var([p[-1] for p in seq]))

def discriminant(rows):
    # Bound every coefficient by an l1 bound before using balanced digits.
    e, d, c, b, a = [sum(abs(v) for v in row) for row in rows]
    I = 12*a*e + 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d + 27*a*d*d + 27*b*b*e + 2*c**3
    shift = (4*I**3+J**2).bit_length()+2
    base = 1 << shift
    e, d, c, b, a = [val(row, base) for row in rows]
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    v, rem = divmod(4*I**3-J**2, 27)
    assert rem == 0
    cs = []
    for i in range(6*(len(rows[0])-1)+1):
        z = v & (base-1)
        if z >= base//2:
            z -= base
        cs.append(z)
        v = (v-z) >> shift
    assert not v
    while cs and not cs[-1]:
        cs.pop()
    return cs

assert [sum(row) for row in unpack(4, H(4, 63))] == [24, 154, 154, 24]
assert sturm([2,5,4,1]) == (2,2,0,0)
assert discriminant([[1],[0],[0],[0],[1]]) == [256]

atlas = nx.graph_atlas_g()
small = {a: sorted({canon(a, graph(F.edges)) for F in atlas if len(F) == a})
         for a in range(1, 8)}
eight = set()
for m in small[7]:
    degrees = [a.bit_count() for a in adjacency(7, m)]
    for d in range(4):
        if m.bit_count()+d > 14:
            continue
        for ns in combinations(range(7), d):
            if all(degrees[i]+(i in ns) >= d for i in range(7)):
                eight.add(canon(8, m | (sum(1 << i for i in ns) << 21)))
eight.update(canon(8, ALL[8] ^ m) for m in tuple(eight))
assert len(eight) == 12346
small[8] = sorted(eight)

schedule = {}
def add(name, mask):
    schedule.setdefault(canon(9, mask), set()).add(name)

for a in range(1, 5):
    m = graph(combinations(range(a), 2)) | graph(combinations(range(a, 9), 2))
    for k in range(a+1):
        add("matching", m | graph((i, a+i) for i in range(k)))
for k in range(1, 8):
    for a in range(1, (9-k)//2+1):
        add("overlap", graph(combinations(range(k+a), 2)) |
            graph(combinations(list(range(k))+list(range(k+a, 9)), 2)))
for a in range(1, 9):
    m = graph((i, j) for i in range(a) for j in range(a, 9))
    for z in small[a]:
        add("internal"+str(a), m | z)

example = canon(9, graph(combinations(range(4),2)) | graph(combinations(range(4,9),2))
                | graph((i, i+4) for i in range(4)))
erows = gamma(9, example)
assert [val(row, 2) for row in erows] == [1913625,203015094,2006123040,3089526400,416505984]
edisc = discriminant(erows)
print("schedule", len(schedule), "generation seconds", round(time.monotonic()-start,1),
      "matching example D degree/constant/leading", (len(edisc)-1, edisc[0], edisc[-1]),
      flush=True)

status = Counter()
coverage = Counter()
degrees = Counter()
unfinished = []
cuts = [(-9,4), (-1,5), (-1,53)]
cutpasses = Counter()
for idx, (m, families) in enumerate(schedule.items(), 1):
    rows = gamma(9, m)
    disc = discriminant(rows)
    cert = all(cs and min(cs) >= 0 and max(cs) > 0 for cs in (rows[0], rows[4], disc))
    s = sturm([sum(row) for row in rows])
    status[(cert,s)] += 1
    coverage.update(families)
    degrees[len(disc)-1] += 1
    goodcuts = []
    for i, (p,q) in enumerate(cuts):
        cs = [sum(row[j]*p**k*q**(4-k) for k,row in enumerate(rows))*(-1)**(i+1)
              for j in range(9)]
        goodcuts.append(min(cs) >= 0 and max(cs) > 0)
    cutpasses[tuple(goodcuts)] += 1
    if not cert or s != (4,4,0,0):
        more = [(z, sturm([val(row,z) for row in rows])) for z in (2,3,5,10,100,10**6)]
        unfinished.append((m, sorted(families), s, more))
        if any(c[0] > c[1]-c[3] for _,c in [(1,s)]+more):
            print("CANDIDATE", unfinished[-1], "rows", rows, flush=True)
            break
    if idx % 2000 == 0:
        print("checked", idx, "elapsed", round(time.monotonic()-start,1), flush=True)
    if time.monotonic()-start > 268:
        break
print("checked/scheduled", idx, len(schedule), "last labeled mask", m)
print("axis certificate and Sturm", dict(status), "discriminant degrees", dict(degrees))
print("coverage (classes may overlap)", dict(coverage))
print("coefficientwise rational cut tests", dict(cutpasses))
print("exceptions", len(unfinished), unfinished[:10], "elapsed", round(time.monotonic()-start,1))
```
