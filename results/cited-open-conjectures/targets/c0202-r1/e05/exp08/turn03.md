```python
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import networkx as nx
import numpy as np

start = monotonic()

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    t = 0
    while x:
        t ^= x
        x >>= 1
    return t

def rot(x, s, n):
    return ((x << s) & ((1 << n) - 1)) | (x >> (n - s))

@lru_cache(None)
def autom(q, n):
    if q == 0:
        return [(0, 0)]
    if q == 1 << n:
        return [(-1, -1)]
    z = (q & -q).bit_length() - 1
    m, t = n - z, q >> z
    p = tuple(map(int, f"{gray(t):0{m}b}"))
    bits = tuple(map(int, f"{t:0{m}b}"))
    fail = [0] * m
    for i in range(1, m):
        k = fail[i-1]
        while k and p[k] != p[i]:
            k = fail[k-1]
        fail[i] = k + (p[k] == p[i])
    A = []
    for i in range(m):
        row = []
        for b in (0, 1):
            j = A[fail[i-1]][b] if i else 0
            if j < 0 or (b != p[i] and bits[i]):
                row.append(-1)
            elif b == p[i]:
                row.append(i+1 if i+1 < m else fail[-1])
            else:
                row.append(j)
        A.append(tuple(row))
        if row[p[i]] < 0:
            break
    return A

@lru_cache(None)
def ge(q, n):
    A = autom(q, n)
    M = np.zeros((len(A), len(A)), dtype=np.int64)
    for i, row in enumerate(A):
        for j in row:
            if j >= 0:
                M[i, j] += 1
    c = int(np.trace(np.linalg.matrix_power(M, n)))
    c -= int(q == 0) + int(q <= rank((1 << n) - 1))
    assert c >= 0 and c % n == 0
    return c // n

def endpoints(lo, hi, n):
    def select(target):
        l, h = lo, hi
        while h-l > 1:
            m = (h+l)//2
            if ge(m, n) > target:
                l = m
            else:
                h = m
        return l
    return select(ge(lo, n)-1), select(ge(hi, n))

@lru_cache(None)
def profile(q, n, s):
    # s=0 counts (weight, cyclic 01 count); s>0 counts by weight,
    # forbidding a pair of ones at cyclic separation s.
    A = autom(q, n)
    memory = s or 1
    mask = (1 << memory) - 1
    stride = 1 if s else (n+1)//2 + 1
    bytewidth = (n+8)//8
    width = 8*bytewidth
    states = [(0, 0)]
    ix = {states[0]: 0}
    zero, one = [], []
    for i, (a, hist) in enumerate(states):
        for b, j in enumerate(A[a]):
            if j < 0 or (s and b and (hist >> (s-1)) & 1):
                continue
            dest = (j, ((hist << 1) | b) & mask)
            if dest not in ix:
                ix[dest] = len(states)
                states.append(dest)
            if b:
                one.append((i, ix[dest], width*(stride + int(not s and hist == 0))))
            else:
                zero.append((i, ix[dest]))
    # Each packed coefficient fits: a deterministic start has <=2^n
    # paths, and each accepted cyclic word has a unique closed start
    # (both the matched suffix and the bit history synchronize).
    d = len(states)
    packed = 0
    for root in range(d):
        f = [0]*d
        f[root] = 1
        for _ in range(n):
            h = [0]*d
            for i, j in zero:
                h[j] += f[i]
            for i, j, shift in one:
                h[j] += f[i] << shift
            f = h
        packed += f[root]
    data = packed.to_bytes(bytewidth*stride*(n+1), "little")
    C = {}
    for w in range(n+1):
        for r in range(stride):
            i = bytewidth*(w*stride+r)
            c = int.from_bytes(data[i:i+bytewidth], "little")
            if r == 0:
                c -= int(w == 0 and q == 0)
                c -= int(not s and w == n and q <= rank((1 << n)-1))
            assert c >= 0 and c % n == 0, (q, n, s, w, r, c)
            if c:
                C[(w, r) if not s else w] = c//n
    if not s:
        assert sum(C.values()) == ge(q, n)
    return C

def difference(lo, hi, n, s):
    U, V = profile(lo, n, s), profile(hi, n, s)
    C = {t: U.get(t, 0)-V.get(t, 0) for t in U.keys() | V.keys()}
    assert min(C.values(), default=0) >= 0
    return {t:c for t, c in C.items() if c}

def wr(x, n):
    return x.bit_count(), (x & ~rot(x, 1, n)).bit_count()

def height(x, s, n):
    return x.bit_count() - 2*bool(x & rot(x, s, n))

def flowtest(C, u, v):
    D = {t: 2*c - int(t == u) - int(t == v) for t, c in C.items()}
    assert u in D and v in D and min(D.values()) >= 0
    even = sum(d for (w,r), d in D.items() if w % 2 == 0)
    odd = sum(D.values()) - even
    G = nx.DiGraph()
    G.add_nodes_from(("s", "t"))
    for (w, r), d in D.items():
        if not d:
            continue
        if w % 2:
            G.add_edge((w,r), "t", capacity=d)
        else:
            G.add_edge("s", (w,r), capacity=d)
            for dw in (-1, 1):
                for dr in (-1, 0, 1):
                    h = (w+dw, r+dr)
                    if D.get(h, 0):
                        G.add_edge((w,r), h, capacity=min(d, D[h]))
    value = nx.maximum_flow_value(G, "s", "t", flow_func=nx.algorithms.flow.preflow_push)
    return even, odd, value

def crossings(C, u, v):
    lo, hi = min(C), max(C)
    f = 0
    bad, interior = [], []
    for k in range(hi+1):
        f = 2*C.get(k, 0) - int(u == k) - int(v == k) - f
        if lo <= k < hi:
            interior.append((f,k))
        if f < 0 or (lo <= k < hi and f == 0) or (k == hi and f != 0):
            bad.append((k,f))
    assert bad or sum(f for f,k in interior) == sum(C.values())-1
    return bad, interior

# Check all four marking conventions and cyclic wraparound directly.
n = 11
mins = sorted({min(rank(rot(x,j,n)) for j in range(n)) for x in range(1,(1<<n)-1)})
for q in range(1025):
    lo = q << (n-10)
    words = [gray(t) for t in mins if t >= lo]
    assert profile(lo,n,0) == Counter(wr(x,n) for x in words)
    for s in (1,2,4):
        assert profile(lo,n,s) == Counter(x.bit_count() for x in words if not x & rot(x,s,n))
print("n=11 all 4100 threshold profiles matched direct enumeration", flush=True)

n = 59
B = 1 << (n-10)
cuts = [ge(q*B,n) for q in range(1025)]
rows = []
joins = Counter()
largest_join = None
for q in range(1024):
    if cuts[q] == cuts[q+1]:
        continue
    a,b = endpoints(q*B,(q+1)*B,n)
    for t in (a,b):
        assert min(rank(rot(gray(t),j,n)) for j in range(n)) == t
    if rows:
        prev = rows[-1][2]
        x,y = gray(prev),gray(a)
        d = min((x ^ rot(y,j,n)).bit_count() for j in range(n))
        joins[(x^y).bit_count(),d] += 1
        key = (a-prev,prev,a,(x^y).bit_count(),d)
        largest_join = key if largest_join is None else max(largest_join,key)
        if d != 1:
            print("COUNTEREXAMPLE join (gap,rankA,rankB,displayed,rotational)",key,flush=True)
    rows.append((q,a,b))
print("occupied bins",len(rows),"nonconstant necklaces",cuts[0],
      "join (displayed,rotational) histogram",dict(joins),"largest join",largest_join,flush=True)

Wbins = {}
total_by_weight = Counter()
flow_bad, weight_bad, sizes = [], [], []
flow_units = 0
for i,(q,a,b) in enumerate(rows):
    C = difference(q*B,(q+1)*B,n,0)
    W = Counter()
    for (w,r),c in C.items():
        W[w] += c
    assert sum(W.values()) == cuts[q]-cuts[q+1]
    Wbins[q] = W
    total_by_weight.update(W)
    u,v = wr(gray(a),n),wr(gray(b),n)
    err,_ = crossings(W,u[0],v[0])
    if err:
        weight_bad.append((q,a,b,err))
    even,odd,value = flowtest(C,u,v)
    if even != odd or even != value:
        flow_bad.append((q,a,b,even,odd,value))
        print("flow obstruction",flow_bad[-1],flush=True)
    flow_units += value
    sizes.append(len(C))
    if (i+1)%50 == 0:
        print("weight/run bins finished",i+1,"seconds",round(monotonic()-start,1),flush=True)
assert total_by_weight == {k:comb(n,k)//n for k in range(1,n)}
print("weight failures",weight_bad,"flow failures",flow_bad,"sum of flow values",flow_units,
      "expected if all passed",cuts[0]-len(rows),"occupied type range",(min(sizes),max(sizes)),
      "seconds",round(monotonic()-start,2),flush=True)

for s in (1,2,4):
    failures = []
    least = None
    tests = tight = no_pair_total = 0
    for q,a,b in rows:
        W = Wbins[q]
        no = difference(q*B,(q+1)*B,n,s)
        assert all(0 <= c <= W[k] for k,c in no.items())
        no_pair_total += sum(no.values())
        H = Counter(no)
        for k,c in W.items():
            present = c-no.get(k,0)
            if present:
                assert k >= 2
                H[k-2] += present
        assert sum(H.values()) == sum(W.values())
        err, interior = crossings(H,height(gray(a),s,n),height(gray(b),s,n))
        if err:
            failures.append((q,a,b,err))
        for f,k in interior:
            tests += 1
            tight += f == 1
            key = (f,q,k)
            least = key if least is None else min(least,key)
    # Multiplication by s permutes positions of the 59-cycle.
    # Count k independent vertices on that cycle, then divide by 59.
    expected_no_pair = sum(comb(n-k,k)//(n-k) if comb(n-k,k)%(n-k)==0
                           else (n*comb(n-k,k)//(n-k))//n
                           for k in range(1,n//2+1))
    assert no_pair_total == expected_no_pair
    print("s",s,"height failures",failures,"occupied interior cuts",tests,
          "unit crossings",tight,"minimum (crossings,bin,k)",least,
          "pair-free necklaces",no_pair_total,"seconds",round(monotonic()-start,2),flush=True)
```
