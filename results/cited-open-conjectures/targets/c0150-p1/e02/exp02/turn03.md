```python
from itertools import combinations
from math import comb

# Rooted types are multisets of previously generated child types.
children, size = [], []
def forests(n, start=0):
    if n == 0:
        yield ()
        return
    for i in range(start, len(size)):
        if size[i] > n:
            break
        for tail in forests(n-size[i], i):
            yield (i,) + tail

counts = []
for n in range(1, 7):
    layer = sorted(forests(n-1))
    children.extend(layer)
    size.extend([n]*len(layer))
    counts.append(len(layer))
triples = list(combinations(range(len(size)), 3))
assert counts == [1, 1, 2, 4, 9, 20] and len(triples) == 7770
print("Rooted counts:", counts, "pairs:", len(triples), flush=True)

p = 167772161
q = pow(2, -1, p)
m = [pow(1-pow(q, k, p), -1, p) for k in range(1, 59)]

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return [x % p for x in c]

def value(Q):
    return sum(x*y for x, y in zip(Q, m)) % p

def send(Q):
    return [value(Q)] + [-x % p for x in Q]

G = []
for ch in children:
    Q = [1]
    for i in ch:
        Q = mul(Q, G[i])
    G.append(send(Q))

# Pack z-coefficients into integer digits. A central evaluation multiplies
# three hub messages (at most 20 digits each) and the reversed moment array.
# The bound ensures no carries, even before reduction modulo p.
B = 1 << 128
assert 20**3 * (p-1)**4 < B
def pack(poly):
    return int.from_bytes(b''.join(x.to_bytes(16, 'little') for x in poly), 'little')

kernel = pack(m[::-1])
shift = 128*57
window = (1 << (shift+128))-1
def extract(x):
    return ((x >> shift) & (B-1)) % p

leaf = children.index(())
paths = [leaf]
for _ in range(4):
    paths.append(children.index((paths[-1],)))
control = (paths[4], children.index((leaf, paths[2])), children.index((paths[1], paths[1])))
assert len({G[i][0] for i in control}) == 1

def differences(t):
    W = [[(1+t*(g[0]-1)) % p] + [t*x % p for x in g[1:]] for g in G]
    H, K = [], []
    for wi in W:
        sq = mul(wi, wi)
        row = [pack(send(mul(sq, wj))) for wj in W]
        H.append(row)
        K.append([(h*kernel) & window for h in row])
    def side(a, b, c):
        return extract(H[a][b]*H[b][c]*K[c][a])
    a, b, c = control
    ctl = side(a,b,c), side(a,c,b)
    if t == 1:
        def direct(i,j,k):
            hubs = [send(mul(mul(W[u], W[u]), W[v]))
                    for u,v in ((i,j), (j,k), (k,i))]
            return value(mul(mul(hubs[0], hubs[1]), hubs[2]))
        assert ctl == (direct(a,b,c), direct(a,c,b))
    return [(side(a,b,c)-side(a,c,b)) % p for a,b,c in triples], ctl

def code(i):
    return '(' + ''.join(code(j) for j in children[i]) + ')'

def summarize(label, ds):
    prod = 1
    ties = []
    for abc, d in zip(triples, ds):
        prod = prod*d % p
        if d == 0:
            ties.append(tuple(code(i) for i in abc))
    print(label, "ties:", len(ties), "product of squared differences:", prod*prod % p,
          "first tied triples:", ties[:10], flush=True)

full, ctl = differences(1)
print("p:", p, "q=1/2:", q, "P5 endpoint/neighbor/middle at t=1:", ctl, flush=True)
summarize("t=1 (all actual trees)", full)

# The slot multiplicities force t^3 | Delta(t), and there are nine slots.
# Interpolate Delta(t)/t^3, of degree <= 6, at zero using nodes 1,...,7.
cubic = [0]*len(triples)
ctl3 = 0
for t in range(1, 8):
    ds, lr = (full, ctl) if t == 1 else differences(t)
    w = (-1)**(t-1)*comb(7,t)*pow(t**3, -1, p) % p
    cubic = [(x+w*d) % p for x,d in zip(cubic,ds)]
    ctl3 = (ctl3+w*(lr[0]-lr[1])) % p
summarize("cubic coefficient, baseline G0=1", cubic)
print("P5 control cubic difference:", ctl3, flush=True)
```
