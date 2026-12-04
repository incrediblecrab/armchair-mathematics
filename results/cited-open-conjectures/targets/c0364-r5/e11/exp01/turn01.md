```python
from collections import Counter
from functools import lru_cache
import gzip, json, os, tempfile

# Store only generated numerical data, in a fresh directory.
work = tempfile.mkdtemp(prefix="ktt_slice_", dir=".")
N, n, bits = 16, 5, 7
zero = (0,) * n

@lru_cache(None)
def parts(s, cap, length):
    if not length:
        return ((),) if s == 0 else ()
    return tuple((a,) + p for a in range(min(s, cap), -1, -1)
                 for p in parts(s-a, a, length-1))

def pack(p):
    return sum(x << (bits*i) for i, x in enumerate(p))

def key(a, b, v):
    return pack(a) + (pack(b) << 35) + (pack(v) << 70)

def unpack(k):
    z = tuple((k >> (bits*i)) & 127 for i in range(15))
    return z[:5], z[5:10], z[10:]

def tableaux(a, v, target=None, cap=None):
    # Right to left within each row, top to bottom. In this order the
    # right and upper neighbours, and the whole ballot prefix, are known.
    cells = [(r,j) for r in range(n) for j in range(v[r]-1, a[r]-1, -1)]
    idx = {p:i for i,p in enumerate(cells)}
    spec = [(r,idx.get((r,j+1),-1),idx.get((r-1,j),-1)) for r,j in cells]
    val = [0]*len(cells)
    cnt = [0]*n
    result = Counter()
    found = 0
    def visit(i):
        nonlocal found
        if cap is not None and found >= cap:
            return
        if i == len(spec):
            found += 1
            if target is None:
                result[tuple(cnt)] += 1
            return
        r,right,up = spec[i]
        lo = val[up]+1 if up >= 0 else 0
        hi = min(r, val[right]) if right >= 0 else r
        for x in range(lo,hi+1):
            if x and cnt[x] == cnt[x-1]:
                continue
            if target is not None and cnt[x] >= target[x]:
                continue
            cnt[x] += 1
            val[i] = x
            visit(i+1)
            cnt[x] -= 1
    visit(0)
    return result if target is None else found

P = [parts(s,s,n) for s in range(N+1)]
coeff = {}
by_degree = [[] for _ in P]
hist = Counter()
for s in range(N+1):
    for v in P[s]:
        for h in range(s+1):
            for a in P[h]:
                if any(x>y for x,y in zip(a,v)):
                    continue
                for b,c in tableaux(a,v).items():
                    k = key(a,b,v)
                    coeff[k] = c
                    by_degree[s].append(k)
                    if c in (1,3):
                        hist[s,c,"ordered"] += 1
                        if (sum(a),a) <= (sum(b),b):
                            hist[s,c,"unordered"] += 1
                            if a != zero:
                                hist[s,c,"both"] += 1
                                if a[-1] == b[-1] == 0:
                                    hist[s,c,"normalized"] += 1

# Factor in the additive semigroup of positive LR triples. An atom gives
# a stable flag representation: a proper slope-zero Jordan-Hölder split
# would express it as two smaller positive triples, both in this catalog.
atoms = []
first = {}
for layer in by_degree[1:]:
    for k in layer:
        for i,g in enumerate(atoms):
            if k-g in coeff:
                first[k] = i
                break
        else:
            first[k] = len(atoms)
            atoms.append(k)

@lru_cache(None)
def factors(k):
    if k == 0:
        return ()
    i = first[k]
    return (i,) + factors(k-atoms[i])

def flag(k):
    a,b,v = unpack(k)
    p = v[0]
    return p,(a,b,tuple(p-x for x in reversed(v)))

flags = list(map(flag,atoms))
def euler(f,g):
    p,A = f
    q,B = g
    return p*q + sum(x*(y-z) for a,b in zip(A,B)
                     for x,y,z in zip(a,b,(q,)+b[:-1]))

E = [[int(i==j)-euler(f,g) for j,g in enumerate(flags)]
     for i,f in enumerate(flags)]
assert all(x>=0 for row in E for x in row)

def contract(A,i):
    keep = [j for j in range(len(A)) if j!=i]
    assert A[i][i] == 0
    return [[A[j][k]+A[j][i]*A[i][k] for k in keep] for j in keep]

def quotient_dim(A,m):
    # Traces live within strongly connected components.
    if not m:
        return 0
    if len(m)==1:
        l = A[0][0]
        return 0 if not l else m[0] if l==1 else 1+(l-1)*m[0]**2
    R = [{j for j,x in enumerate(row) if x} | {i} for i,row in enumerate(A)]
    for k in range(len(m)):
        for r in R:
            if k in r:
                r.update(R[k])
    C = [i for i in range(len(m)) if i in R[0] and 0 in R[i]]
    if len(C)<len(m):
        D = [i for i in range(len(m)) if i not in C]
        return sum(quotient_dim([[A[j][k] for k in S] for j in S],
                                [m[j] for j in S]) for S in (C,D))
    for i,d in enumerate(m):
        incoming = sum(row[i]*v for row,v in zip(A,m))
        outgoing = sum(x*v for x,v in zip(A[i],m))
        if not A[i][i] and d>=min(incoming,outgoing):
            return quotient_dim(contract(A,i),m[:i]+m[i+1:])
    # Strongly connected, not an oriented cycle, satisfying both simple-
    # dimension-vector Euler inequalities: generic stabilizer is scalar.
    return 1-sum(d*d for d in m)+sum(x*m[i]*m[j] for i,row in enumerate(A)
                                       for j,x in enumerate(row))

def stabilized(b,u):
    B,U = Counter(factors(b)),Counter(factors(u))
    ids = sorted(B.keys() | U.keys())
    A = [[E[i][j] for j in ids] for i in ids]
    T = 0
    while any(U[x] for x in ids):
        i = next(i for i,x in enumerate(ids) if U[x] and
                 all(not A[j][i] for j,y in enumerate(ids) if U[y]))
        x = ids[i]
        incoming = sum(A[j][i]*B[y] for j,y in enumerate(ids))
        T = max(T, (incoming-B[x]+U[x]-1)//U[x])
        A = contract(A,i)
        ids.pop(i)
    return quotient_dim(A,[B[x] for x in ids]),T

print("catalog size",len(coeff),"atoms",len(atoms),
      "atom (unit coefficient,loops) histogram",
      dict(Counter((coeff[g],E[i][i]) for i,g in enumerate(atoms))))
print("Cumulative counts by output size; columns = ordered, unordered,"
      " unordered both nonempty, unordered both nonempty normalized")
for s in range(8,N+1):
    print(s, *[[sum(hist[j,c,label] for j in range(1,s+1))
                for label in ("ordered","unordered","both","normalized")]
               for c in (3,1)])

b = key((4,2,0,0,0),(3,2,1,1,0),(6,3,2,1,1))
assert coeff[b] == 3
H = Counter()
thresholds = Counter()
hits = []
for layer in by_degree[1:11]:
    for u in layer:
        if coeff[u] != 1:
            continue
        d,T = stabilized(b,u)
        a,m,v = unpack(b+u)
        unit = tableaux(a,v,m,4)
        H[unit,d] += 1
        thresholds[T] += 1
        if unit==3 and d>=3:
            hits.append((unpack(u),d,T))
print("Explicit seed",unpack(b),"stable atoms",
      [unpack(atoms[i]) for i in factors(b)])
print("All ordered positive coefficient-one directions of output size 1..10:",
      "histogram (min(4,c(b+u)), stabilized dimension)",sorted(H.items()))
print("Sufficient stabilization thresholds",sorted(thresholds.items()))
print("High-dimensional hits requiring persistence check:",len(hits),hits[:10])
for u0 in [((2,),(8,),(10,)),((4,),(6,),(9,1))]:
    u = key(*(p+(0,)*(5-len(p)) for p in u0))
    print("control",u0,"(dimension,T)",stabilized(b,u),
          "direction atoms",[unpack(atoms[i]) for i in factors(u)])

path = os.path.join(work,"catalog.json.gz")
with gzip.open(path,"wt",encoding="ascii",compresslevel=3) as f:
    json.dump([atoms,E,[[[k,coeff[k],first.get(k,-1)] for k in layer]
                         for layer in by_degree]],f,separators=(",",":"))
print("Generated catalog for next batch:",path)
```
