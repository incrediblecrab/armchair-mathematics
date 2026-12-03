```python
from functools import cache
from itertools import combinations
from hashlib import sha256

# Check whether the 18 remaining classes are already resolved by the log's
# fiber certificates. A verified matrix colors holes with 2^c colors:
# distinct holes of the same color have disjoint witness masks.
records = [
    (18002493968,24),(811647379,8),(811647875,8),(828424579,8),
    (18011144976,8),(22436008596,24),(26601087896,24),(1893843863,8),
    (1910621063,8),(2976040843,8),(20155909515,8),(7754325095,8),
    (11923729507,8),(29252859500,8),(31383699060,8),(33539636344,8),
    (7758658791,24),(16357244135,8)]
FULL = (1 << 35) - 1

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a

def rot(x, s, n):
    return ((x << s) & ((1 << n)-1)) | (x >> (n-s))

def rref(rows):
    piv = {}
    for w in rows:
        while w:
            j = w.bit_length()-1
            if j not in piv:
                piv[j] = w
                break
            w ^= piv[j]
    for j in sorted(piv):
        for k in piv:
            if k > j and (piv[k] >> j) & 1:
                piv[k] ^= piv[j]
    return tuple(piv[j] for j in sorted(piv))

def span(basis):
    ws = [0]
    for x in basis:
        ws.extend([w^x for w in ws])
    return ws

@cache
def children(V):
    k = len(V)
    # Hyperplanes of V, indexed by the nonzero functionals on its basis.
    out = []
    for a in range(1,1<<k):
        j = (a & -a).bit_length()-1
        out.append(rref([V[i] ^ (V[j] if a>>i & 1 else 0)
                         for i in range(k) if i != j]))
    return tuple(out)

@cache
def nonzero_space_mask(V):
    return sum(1 << x for x in span(V) if x)

@cache
def forbidden(n, X):
    return sum(1 << v for v in range(1,1<<n)
               if any(not (v & rot(X,t,n)) for t in range(n)))

@cache
def flag(n, constraints):
    @cache
    def path(V):
        k = len(V)
        if nonzero_space_mask(V) & constraints[k]:
            return None
        if not k:
            return ()
        for W in children(V):
            chain = path(W)
            if chain is not None:
                # Any vector in V outside W extends the prefix basis.
                diff = nonzero_space_mask(V) & ~nonzero_space_mask(W)
                f = (diff & -diff).bit_length()-1
                return chain + (f,)
        return None
    return path(tuple(1<<j for j in range(n)))

@cache
def outer(n,X):
    k = X.bit_count()
    if not k:
        return ()
    cons = [0]*(n+1)
    cons[k] = forbidden(n,X)
    fs = flag(n,tuple(cons))
    return None if fs is None else fs[:k]

def certificate(D,m):
    q = 35//m
    fibers = tuple(sum(1<<(i%q) for i in bits(D) if i%m==j) for j in range(m))
    cons = [0]*(q+1)
    for X in fibers:
        if X:
            cons[X.bit_count()] |= forbidden(q,X)
    fs = flag(q,tuple(cons))
    if fs is None:
        return None
    rows = []
    layers = []
    for j,f in enumerate(fs,1):
        K = sum(1<<i for i,X in enumerate(fibers) if X.bit_count()>=j)
        if not K:
            break
        gs = outer(m,K)
        if gs is None:
            return None
        layers.append((f,gs))
        for g in gs:
            rows.append(sum(1<<i for i in range(35) if (f>>(i%q)) & (g>>(i%m)) & 1))
    assert len(rows)==D.bit_count()
    assert all(len(rref(w & rot(D,t,35) for w in rows))==len(rows) for t in range(35))
    return rows,layers

def orthogonal(rows):
    E = rref(rows)
    piv = {v.bit_length()-1 for v in E}
    return [sum(1<<(v.bit_length()-1) for v in E if v>>j & 1) | (1<<j)
            for j in range(35) if j not in piv]

unresolved = []
digest = sha256()
for B,rs in records:
    found = False
    for side,D in (("B",B),("C",FULL^B)):
        for m in (5,7):
            z = certificate(D,m)
            if z is None:
                continue
            rows,layers = z
            if side=="C":
                rows=orthogonal(rows)
            b=B.bit_count()
            assert len(rows)==b
            for t in range(35):
                assert len(rref(w & rot(B,t,35) for w in rows))==b
            for w in rows:
                digest.update(w.to_bytes(5,"little"))
            print("CERT",B,"b",b,"side",side,"m",m,"layers",layers,flush=True)
            found=True
            break
        if found:
            break
    if not found:
        unresolved.append((B,rs))
        print("NEEDS MASK SEARCH",B,list(bits(rs)),flush=True)
print("Already certified",len(records)-len(unresolved),"of",len(records),
      "verified-matrix SHA256",digest.hexdigest())
print("Unresolved (B, r-bitset):",unresolved)
```
