```python
from functools import reduce
from operator import xor

# F4 = F2[a]/(a^2+a+1), encoded 0,1,a,a+1 as 0,1,2,3.
F = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (None,1,3,2)

# A polynomial in z uses two integer bit planes for its F4 coefficients.
def scale(e, p):
    a,b = p
    return ((0,0), (a,b), (b,a^b), (a^b,a))[e]

def path(edges):
    prev, cur = (1,0), (2,0)  # empty path, one vertex
    for e in edges:
        a,b = scale(e, prev)
        prev, cur = cur, ((cur[0]<<1)^a, (cur[1]<<1)^b)
    return cur

def cycle(e):
    a,b = path(e[:-1])               # closing edge absent
    c,d = scale(e[-1], path(e[1:-2])) # closing edge present
    return a^c, b^d

def typ(e):
    w = [1]
    for v in e[:-1]:
        w.append(inv[F[v][w[-1]]])
    c = F[e[-1]][F[w[-1]][w[0]]]
    return w + [F[v][inv[c] if i%2 == 0 else c] for i,v in enumerate(w)]

# Reconstruct the actual vertices from (1), starting at the all-zero edge.
def certify(word):
    n = len(word)//2
    k = 2*n-4
    l = r = (0,)*(k+1)
    vertices = []
    def rhs(l,r,i):
        return F[r[0]][l[i-2]] if i%4 in (2,3) else F[l[0]][r[i-2]]
    for u,v in zip(word[::2],word[1::2]):
        assert u and v
        vertices.extend((l,r))
        ll = [l[0]^u]+[0]*k
        ll[1] = r[2]^F[r[0]][ll[0]]
        for i in range(2,k+1):
            ll[i] = r[i]^rhs(ll,r,i)
        rr = [r[0]^v]+[0]*k
        for i in range(2,k+1):
            rr[i] = ll[i]^rhs(ll,rr,i)
        l,r = tuple(ll),tuple(rr)
    assert (l,r) == tuple(vertices[:2])
    for j in range(0,2*n,2):
        l = vertices[j]
        for r in (vertices[j-1],vertices[j+1]):
            assert l[1] == l[2] and r[1] == 0
            assert all(l[i]^r[i] == rhs(l,r,i) for i in range(2,k+1))
    distinct = len({(i%2,v) for i,v in enumerate(vertices)})
    assert distinct == 2*n
    return k, distinct

N = 257
# row[h] bit i is [t^(h-2i)] (t+t^-1)^h, by Pascal recurrence.
row = [1]
for h in range(N+2):
    row.append(row[-1] ^ (row[-1]<<1))

tested = 0
success = []
for n in range(3,N+1,2):
    m = n+2
    A = 1 << m.bit_count()
    discrepancies = []
    for d in range(1,n//2+1):
        e = [1]*n
        e[0],e[d] = 2,3
        p,hi = cycle(e)
        assert not hi
        degrees = [h for h in range(n+1) if p>>h & 1]
        assert all((n-h)%2 == 0 for h in degrees)
        cand = reduce(xor, (row[h+2]<<((n-h)//2) for h in degrees), 0)
        claimed = reduce(xor, ((1<<i)^(1<<(m-i)) for i in (0,1,2,d+1)), 0)
        assert cand == claimed
        overlap = (row[m]&cand).bit_count()
        assert overlap == (4 if d == 1 else
                           4 + 2*int((2&m)==2) + 2*int(((d+1)&m)==d+1))
        D = (row[m]^cand).bit_count()
        discrepancies.append(D)
        tested += 1
        assert (D == 0) == (p == 1<<n)
        if not D:
            word = typ(e)
            k,length = certify(word)
            success.append((n,d))
            if n == 9:
                print("n=9: type, k, distinct cyclic vertices:",word,k,length)
            if n == 5:
                print("doubled n=5: type, (k, distinct cyclic vertices):",
                      word*2,certify(word*2))
        if n == 11:
            print("n=11: d, nonleading degrees of P, Laurent discrepancy:",
                  d,degrees[:-1],D)
    assert min(discrepancies) == A-(4 if n%4 == 3 else 8)
expected = sorted({(2**s-1,1) for s in range(2,10) if 2**s-1 <= N}
                  | {(2**s+1,2) for s in range(2,10) if 2**s+1 <= N})
assert success == expected
print("Exact profiles checked:",tested)
print("All zero-discrepancy (n,d), also certified using (1):",success)
```
