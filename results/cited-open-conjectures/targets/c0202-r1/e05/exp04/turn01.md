```python
from functools import lru_cache
from collections import Counter
import gzip, hashlib, json, tempfile

def gray(r):
    return r ^ (r >> 1)

def rank(x):
    for h in (1, 2, 4, 8, 16, 32):
        x ^= x >> h
    return x

def minimum(x, n):
    mask = (1 << n) - 1
    best = rank(x)
    for _ in range(n - 1):
        x = ((x << 1) & mask) | (x >> (n - 1))
        best = min(best, rank(x))
    return best

@lru_cache(maxsize=250000)
def cell(n, k, p):
    # The cell consists of ranks with k-bit prefix p. Return 0 if occupied,
    # a positive excluding shift if available, or -1 for automaton exclusion.
    for j in range(1, k):
        m = (1 << (k - j)) - 1
        other = (p & m) ^ (m if (p >> (k - j)) & 1 else 0)
        if other < p >> j:
            return j

    z = n - k
    lo = p << z
    x = (gray(p) << z) | ((1 << z) - 1)
    r = rank(x)
    mask = (1 << n) - 1
    for _ in range(n - 1):
        top = r >> (n - 1)
        r = (((r << 1) & mask) ^ ((mask - 1) if top else 0)) | (r & 1)
        if r < lo:
            break
    else:
        return 0
    if not z:
        return -1

    # All rotations must have k-bit rank prefix >= p, and at least one must
    # have prefix p. The latter fixes a displayed raw-word prefix u=gray(p).
    u = [int(c) for c in f"{gray(p):0{k}b}"]
    pb = [int(c) for c in f"{p:0{k}b}"]
    fail = [0] * (k + 1)
    for i in range(1, k):
        j = fail[i]
        while j and u[i] != u[j]:
            j = fail[j]
        fail[i + 1] = j + (u[i] == u[j])

    # A forbidden factor is u[:i] followed by 1-u[i], for pb[i]=1.
    tr = []
    for i in range(k + 1):
        row = []
        for b in (0, 1):
            t = tr[fail[i]][b] if i else 0
            if t < 0 or (i < k and b != u[i] and pb[i]):
                t = -1
            elif i < k and b == u[i]:
                t = i + 1
            row.append(t)
        tr.append(row)

    # Immediately after u, the longest matched prefix has length k.
    # Close a walk by appending z unrestricted bits, then u across the seam.
    S = {k}
    for _ in range(z):
        T = {t for s in S for t in tr[s] if t >= 0}
        if T == S:
            break
        S = T
    for b in u:
        S = {tr[s][b] for s in S if tr[s][b] >= 0}
        if not S:
            return -1
    assert S == {k}
    return 0

def blocks(L, R, reverse=False):
    while L < R:
        v = R if reverse else L
        h = min((v & -v) if v else 1 << (R-L).bit_length(),
                1 << ((R-L).bit_length()-1))
        a = R-h if reverse else L
        yield a, h
        if reverse:
            R -= h
        else:
            L += h

def extremum(n, C, left):
    # [1,2^(n-1)) excludes both constants and includes every nonconstant minimum.
    L, R = (1, C) if left else (C, 1 << (n-1))
    for base, size in blocks(L, R, left):
        z = size.bit_length()-1
        k, p = n-z, base >> z
        if cell(n, k, p):
            continue
        while k < n:
            k += 1
            preferred = 2*p + int(left)
            p = preferred if not cell(n, k, preferred) else preferred ^ 1
        return p
    raise ValueError(("unoccupied side", n, C, left))

@lru_cache(maxsize=250000)
def check_empty(n, k, p):
    reason = cell(n, k, p)
    assert reason
    u = f"{gray(p):0{k}b}"
    if reason > 0:
        assert rank(int(u[reason:], 2)) < (p >> reason)
        return reason
    # Independent verifier: construct states and forbidden factors literally,
    # without failure links, integer rank rotation, or the search transition table.
    bad = tuple(u[:i] + str(1-int(u[i])) for i in range(k)
                if (p >> (k-1-i)) & 1)
    states = {u[:i] for i in range(k+1)}
    edges = {}
    for s in states:
        for b in "01":
            t = s+b
            if t.endswith(bad):
                continue
            while t not in states:
                t = t[1:]
            edges[s,b] = t
    S = {u}
    for chars in ["01"]*(n-k) + list(u):
        S = {edges[s,b] for s in S for b in chars if (s,b) in edges}
    assert not S, (n,k,p,S)
    return -1

# Cross-check every prefix cell, including occupied ones, at small lengths.
for n in range(2, 10):
    minima = {minimum(x,n) for x in range(1 << n)}
    for k in range(1, n+1):
        prefixes = {r >> (n-k) for r in minima}
        for p in range(1 << k):
            assert (cell(n,k,p) == 0) == (p in prefixes), (n,k,p)
print("oracle cross-check passed: every prefix at n=2..9", flush=True)

n, k = 53, 41
U = "000011"
rows, certs = {}, {}
for interpretation in ("word", "rank"):
    labels = {}
    for v in range(32):
        if v.bit_count() % 2 == 0:
            continue
        V = f"{v:05b}"
        for w in range(128):
            W = f"{w:07b}"
            h = int(U+V+U+W+U+V+U, 2)
            p = rank(h) if interpretation == "word" else h
            for side in (0,1):
                C = (p+side) << 12
                labels.setdefault(C, []).append((v,w,side,p))
    for C in sorted(labels):
        if C in rows:
            continue
        a, b = extremum(n,C,True), extremum(n,C,False)
        assert a < C <= b and a == minimum(gray(a),n) and b == minimum(gray(b),n)
        for L,R in ((a+1,C),(C,b)):
            for base,size in blocks(L,R):
                z = size.bit_length()-1
                key = (n,n-z,base >> z)
                if key not in certs:
                    certs[key] = check_empty(*key)
        rows[C] = (a,b)
    pairs = {rows[C] for C in labels}
    failures = [(a,b) for a,b in sorted(pairs) if (a^b) & ((a^b)+1)]
    viable = {p for items in labels.values() for _,_,_,p in items if not cell(n,k,p)}
    print(interpretation, "cuts",len(labels),"occupied central cylinders",len(viable),
          "distinct pairs",len(pairs),"nonunit pairs",sum(b>a+1 for a,b in pairs),
          "displayed failures",len(failures), flush=True)
    for a,b in failures[:5]:
        y = gray(b)
        distances = []
        for _ in range(n):
            distances.append((gray(a)^y).bit_count())
            y = ((y<<1)&((1<<n)-1)) | (y>>(n-1))
        print("FAIL",a,b,f"{gray(a):053b}",f"{gray(b):053b}",distances)
    if viable:
        restricted = [(rows[C][1]-rows[C][0],C,rows[C],items)
                      for C,items in labels.items() if any(p in viable for _,_,_,p in items)]
        print("widest crossing at an occupied cylinder:",max(restricted), flush=True)

artifact = {"n":n, "rows":[[C,*ab] for C,ab in sorted(rows.items())],
            "empty_cells":[[*key,reason] for key,reason in sorted(certs.items())]}
data = json.dumps(artifact, separators=(",",":")).encode()
with tempfile.NamedTemporaryFile(prefix="dd53-cuts-", suffix=".json.gz", dir=".", delete=False) as f:
    f.write(gzip.compress(data,mtime=0))
    print("checked certificate file",f.name,"uncompressed SHA256",hashlib.sha256(data).hexdigest())
print("unique checked empty cells",len(certs),"of which automaton exclusions",
      sum(v == -1 for v in certs.values()))
```
