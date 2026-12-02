```python
import itertools, math
import numpy as np

# Encode a+b*theta as a+7*b, theta^2=3.
z = np.arange(49, dtype=np.int32)
a, b = z % 7, z // 7
add = ((a[:, None]+a)%7 + 7*((b[:, None]+b)%7)).astype(np.uint8)
mul = ((a[:, None]*a+3*b[:, None]*b)%7
       + 7*((a[:, None]*b+b[:, None]*a)%7)).astype(np.uint8)
def power(x, n):
    y = 1
    for _ in range(n):
        y = int(mul[y, x])
    return y

points = (2, 3, 1, 7, 8, 43)
P, S = {}, {}
for x in points:
    A, B, C, D = (np.array([v], dtype=np.uint8) for v in (1, 0, 0, 1))
    for j in range(1, 8):
        # Append M_e on the right, with e=1,...,6 in lexicographic order.
        A, B, C, D = (
            np.repeat(add[mul[A, x], B], 6),
            mul[A[:, None], np.arange(6, 0, -1)].ravel(),
            np.repeat(add[mul[C, x], D], 6),
            mul[C[:, None], np.arange(6, 0, -1)].ravel())
        if j == 6:
            P[x] = A, B, C, D
    S[x] = A, B, C, D

def code(m):
    a, b, c, d = m
    return ((a.astype(np.int32)*7+b)*7+c)*7+d

m = np.array(list(itertools.product(range(7), repeat=4)), dtype=np.int32).T
a, b, c, d = m
det = (a*d-b*c)%7
gl = np.flatnonzero(det)
rank = np.full(2401, -1, dtype=np.int32)
for u in range(1, 7):
    rank[det == u] = (u-1)*336 + np.arange(336)

def queries(t):
    target = m[:, (det == 1) & ((a+d)%7 == t)]
    h, j, k, l = target
    o = np.array([0,1,4,5,2,3,6])[det[gl]]
    A, B, C, D = ((v[gl]*o % 7)[:, None] for v in (d,-b,-c,a))
    ids = code(((A*h+B*k)%7, (A*j+B*l)%7,
                (C*h+D*k)%7, (C*j+D*l)%7))
    out = np.full((2401, len(h)), -1, dtype=np.int32)
    out[gl] = rank[ids]
    assert np.all(out[gl] >= 0)
    return out

Q2, Q3 = queries(2), queries(3)
audit = [int(np.sum((det == 1) & ((a+d)%7 == t))) for t in (1,2,3)]
assert audit == [56,49,42]
p2, p3 = (code(P[x]) for x in (2,3))
s2, s3 = (rank[code(S[x])] for x in (2,3))
assert np.array_equal(s2//336, s3//336)
keys = s2*336 + s3%336
size = np.bincount(keys, minlength=2016*336).astype(np.int32)
start = np.cumsum(size, dtype=np.int32)-size
order = np.argsort(keys, kind="stable").astype(np.int32)
one = int(np.bincount(s2, minlength=2016)[Q2[p2]].sum(dtype=np.int64))
print("SL2 target counts at 1,2,3:", audit)
print("product-one words:", 6**12, "after x=2:", one, flush=True)

def trace(x, p, s):
    a,b,c,d = P[x]
    e,f,g,h = S[x]
    if x == 1:
        return (a[p]*e[s]+b[p]*g[s]+c[p]*f[s]+d[p]*h[s])%7
    return add[add[mul[a[p],e[s]],mul[b[p],g[s]]],
               add[mul[c[p],f[s]],mul[d[p],h[s]]]]

counts = [0]*5
identity_count = 0
best = {}
for lo in range(0, len(p2), 80):
    sl = slice(lo, lo+80)
    keys = (Q2[p2[sl]][:,:,None]*336 + Q3[p3[sl]][:,None,:]%336).ravel()
    hits = size[keys]
    ix = np.flatnonzero(hits).astype(np.int32)
    if not len(ix):
        continue
    n = hits[ix]
    end = np.cumsum(n, dtype=np.int32)
    p = lo + np.repeat(ix//(49*42), n)
    s = order[np.repeat(start[keys[ix]]-(end-n), n) + np.arange(end[-1], dtype=np.int32)]
    counts[0] += len(p)
    for step, x in enumerate(points[2:], 1):
        keep = trace(x, p, s) == power(x, 13)
        p, s = p[keep], s[keep]
        counts[step] += len(p)
    if len(p):
        a,b,c,d = (v[p] for v in P[2])
        e,f,g,h = (v[s] for v in S[2])
        ident = (((a*e+b*g)%7 == 1) & ((a*f+b*h)%7 == 0) &
                 ((c*e+d*g)%7 == 0) & ((c*f+d*h)%7 == 1))
        identity_count += int(ident.sum())
        ids = p.astype(np.int64)*6**7+s
        for flag in (False, True):
            if np.any(ident == flag):
                best[flag] = min(best.get(flag, 6**13), int(ids[ident == flag].min()))

print("cumulative after x=2,3,1,theta,1+theta,1-theta:", [one]+counts)
print("final with identity at x=2:", identity_count)
assert counts[-2] == counts[-1]

def witness(word_id):
    w = []
    for _ in range(13):
        word_id, digit = divmod(word_id, 6)
        w.append(digit+1)
    w.reverse()
    assert math.prod(w)%7 == 1
    coeff = [0]*7
    for mask in range(1 << 13):
        if mask & (((mask << 1) & 8191) | (mask >> 12)):
            continue
        j = mask.bit_count()
        coeff[j] += (-1)**j * math.prod(w[i] for i in range(13) if mask >> i & 1)
    coeff = [u%7 for u in coeff]
    assert coeff == [1,0,0,0,0,0,0]
    matrices = []
    for x in (1,2,3):
        a,b,c,d = 1,0,0,1
        for e in w:
            a,b,c,d = (a*x+b)%7, -a*e%7, (c*x+d)%7, -c*e%7
        matrices.append((a,b,c,d))
        assert (a+d)%7 == x and (a*d-b*c)%7 == 1

    h = [1]
    for e in w[:-1]:
        h.append(pow(e*h[-1], -1, 7))
    C = -w[-1]*h[-1]%7
    steps = h + [(-v*(C if i%2 else pow(C,-1,7)))%7 for i,v in enumerate(h)]
    L, R = [0]*23, [0]*23
    vertices = []
    for j, v in enumerate(steps):
        moving, fixed = (R,L) if j%2 else (L,R)
        moving[0] = (moving[0]+v)%7
        for i in range(2,23):
            rhs = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            moving[i] = (rhs-fixed[i])%7
            if i == 2 and not j%2:
                L[1] = L[2]
        vertices.append((j%2, tuple(moving)))
    residuals = []
    for j in range(26):
        v, u = vertices[j], vertices[(j+1)%26]
        l,r = (u[1],v[1]) if v[0] else (v[1],u[1])
        assert l[1] == l[2] and r[1] == 0
        residuals.extend((l[i]+r[i]-(r[0]*l[i-2] if i%4 in (2,3) else l[0]*r[i-2]))%7
                         for i in range(2,23))
    assert not any(L+R) and len(set(vertices)) == 26 and not any(residuals)
    print("weights:", w, "matching coefficients:", coeff)
    print("row-major matrices at 1,2,3:", matrices)
    print("alternating left-first increments:", steps)
    print("distinct vertices:", len(set(vertices)), "zero cyclic incidence residuals:", residuals.count(0))

if best:
    witness(best[False] if False in best else best[True])
```
