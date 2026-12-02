```python
from itertools import product
from math import comb, gcd
import numpy as np

def binary_ranks(columns):
    ans = []
    for mask in range(1 << len(columns)):
        basis = {}
        for i, v in enumerate(columns):
            if (mask >> i) & 1:
                while v:
                    j = v.bit_length() - 1
                    if j not in basis:
                        basis[j] = v
                        break
                    v ^= basis[j]
        ans.append(len(basis))
    return np.array(ans, dtype=np.int8)

# Central bits 0,1 are the ports. The other ten survive the two 2-sums.
legs = [(0, 2), (1, 3)] + [(2*i, 2*i+1) for i in range(2, 6)]
cols = [0]*12
for i, (a, b) in enumerate(legs):
    cols[a], cols[b] = 1 << i, (1 << i) ^ 63
central = binary_ranks(cols)
classes = [[] for _ in range(4)]  # neither, p only, q only, both
for choices in product(range(2), repeat=6):
    if sum(choices) % 2:
        t = sum(1 << leg[s] for leg, s in zip(legs, choices))
        assert central[t] == 5
        classes[t & 3].append(t)
assert list(map(len, classes)) == [8]*4

# Final subset index, from low to high bits: ten central, three U, six Fano.
N = 1 << 19
f = binary_ranks(range(1, 8))  # Fano port is column 1, bit 0
rf = f[::2]
df = (rf == f[1::2]).astype(np.int8)
ru = np.array([min(2, y.bit_count()) for y in range(8)], dtype=np.int8)
du = (ru == 2).astype(np.int8)
D = 2*df[:, None] + du[None, :]
idx = D[:, :, None] | (4*np.arange(1024))[None, None, :]
offset = (rf-df)[:, None] + (ru-du)[None, :]
parity = np.array([(-1)**i.bit_count() for i in range(N)], dtype=np.int8)

def gamma(relaxed):
    c = central.copy()
    if relaxed:
        c[list(relaxed)] += 1
    r = (c[idx] + offset[:, :, None]).ravel()
    assert r[0] == 0 and r[-1] == 9
    flat = np.ones(N, dtype=bool)
    for i in range(19):
        b = 1 << i
        rr = r.reshape(-1, 2, b)
        flat.reshape(-1, 2, b)[:, 0] &= rr[:, 1] > rr[:, 0]
    groups = [np.flatnonzero(flat & (r == k)) for k in range(10)]

    # Q H* = R, Q_j=(-1)^j(1+...+x^j), R_j=(-x)^j.
    # Solve the top column downwards, exactly modulo x^5.
    pending = [np.zeros((len(a), 5), dtype=np.int64) for a in groups]
    for k in range(5, 10):
        pending[k][:, 9-k] = (-1)**(9-k)
    for g in range(9, 0, -1):
        a = pending[g]
        width = min(5, max(1, 9-g))
        assert np.all(a >= 0) and not a[:, width:].any()
        bound = int(a.max()) * len(a)
        assert 5*bound + max(int(np.abs(v).max()) for v in pending) < 2**62
        sums = np.zeros((N, width), dtype=np.int64)
        sums[groups[g]] = a[:, :width]
        for i in range(19):
            v = sums.reshape(-1, 2, 1 << i, width)
            v[:, 0] += v[:, 1]
        for k in range(g):
            j = g-k
            vals = sums[groups[k]]
            if j % 2 == 0:
                vals = -vals
            for shift in range(min(4, j)+1):
                w = min(width, 5-shift)
                pending[k][:, shift:shift+w] += vals[:, :w]
    h = list(map(int, pending[0][0]))
    assert h[0] == -int(parity[r == 9].sum())  # independent Möbius check
    G = []
    for i, v in enumerate(h):
        G.append(v - sum(comb(8-2*j, i-j)*a for j, a in enumerate(G)))
    return tuple(G)

base = gamma([])
delta = []
for ts in classes:
    single = gamma(ts[:1])
    delta.append(tuple(a-b for a, b in zip(single, base)))
print("baseline", base, "single corrections in neither,p,q,both order", delta, flush=True)

def profile(counts):
    return tuple(a + sum(n*d[j] for n, d in zip(counts, delta))
                 for j, a in enumerate(base))

for counts in [(8,0,0,8), (0,8,8,0), (1,3,5,7)]:
    direct = gamma([t for ts, n in zip(classes, counts) for t in ts[:n]])
    assert direct == profile(counts)
    print("direct profile", counts, direct, flush=True)

def cleared(G, num, den):
    return sum(a*num**j*den**(4-j) for j, a in enumerate(G))

corners = [profile(c) for c in product((0,8), repeat=4)]
tests = [("leading", lambda G: G[4], 1),
         ("-3", lambda G: cleared(G,-3,1), -1),
         ("-1/3 times 3^4", lambda G: cleared(G,-1,3), 1),
         ("-1/16 times 16^4", lambda G: cleared(G,-1,16), -1),
         ("zero", lambda G: G[0], 1)]
separated = True
for label, evaluate, sign in tests:
    vals = list(map(evaluate, corners))
    print(label, "corner range", (min(vals), max(vals)))
    separated &= min(sign*v for v in vals) > 0
print("common separation on all 9^4 profiles:", separated, flush=True)

if not separated:
    # Primitive integer Sturm sequence; elimination scales by positive factors.
    def primitive(p):
        while p and not p[-1]:
            p.pop()
        if not p:
            return []
        d = gcd(*p)
        return [v//abs(d) for v in p]

    def sturm(G):
        p = primitive(list(G))
        q = primitive([i*p[i] for i in range(1,len(p))])
        seq = [p]
        while q:
            seq.append(q)
            b = q if q[-1] > 0 else [-v for v in q]
            rem = p[:]
            while len(rem) >= len(b):
                off, top = len(rem)-len(b), rem[-1]
                rem = [z*b[-1] for z in rem]
                for i, v in enumerate(b):
                    rem[off+i] -= top*v
                rem = primitive(rem)
            p, q = q, [-v for v in rem]
        def variations(vals):
            signs = [v > 0 for v in vals if v]
            return sum(a != b for a,b in zip(signs, signs[1:]))
        left = variations([s[-1]*(-1)**(len(s)-1) for s in seq])
        zero = variations([s[0] for s in seq])
        return left-zero, len(seq[0])-len(seq[-1]), (left,zero)

    histogram = {}
    witness = None
    for counts in product(range(9), repeat=4):
        G = profile(counts)
        assert G[0] > 0
        nr, target, variations = sturm(G)
        histogram[(nr,target)] = histogram.get((nr,target),0)+1
        if nr != target and witness is None:
            witness = (counts, G, variations,
                       [t for ts,n in zip(classes,counts) for t in ts[:n]])
    print("Sturm histogram (distinct negative, square-free degree)", histogram)
    print("first failure (counts, gamma, variations, relaxed masks)", witness)
```
