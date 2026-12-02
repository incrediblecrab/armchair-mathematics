```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import sympy as sp

n = 9
V = (1 << n) - 1
edges = [(i, (i + k) % n) for k in (1, 2) for i in range(n)]
ends = [(1 << i) | (1 << j) for i, j in edges]
N = 1 << len(edges)
pop = int.bit_count

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t - 1) & s

def perm_table(images):
    a = [0] * (1 << len(images))
    for i in range(1, len(a)):
        e = i & -i
        a[i] = a[i ^ e] | (1 << images[e.bit_length() - 1])
    return a

vertex_actions, edge_actions = [], []
for sign in (1, -1):
    for shift in range(n):
        vf = [(shift + sign*i) % n for i in range(n)]
        vertex_actions.append(perm_table(vf))
        pair = []
        for k in (1, 2):
            pair.append(perm_table([vf[i] if sign == 1 else vf[(i+k) % n]
                                    for i in range(n)]))
        edge_actions.append(pair)

vc = [min(a[i] for a in vertex_actions) for i in range(512)]
vr = sorted(set(vc), key=lambda s: (pop(s), s))
E = [sum(1 << j for j, uv in enumerate(ends) if uv & s == uv)
     for s in range(512)]
rk = bytearray(N)
cl, support = [0]*N, [0]*N
for s in range(1, N):
    e = s & -s
    old = s ^ e
    j = e.bit_length()-1
    support[s] = support[old] | ends[j]
    if cl[old] & e:
        rk[s], cl[s] = rk[old], cl[old]
        continue
    rk[s] = rk[old]+1
    u, v = edges[j]
    # The closure stores edges, not all vertex pairs; flood to get the components.
    comp = []
    for z in (u, v):
        vertices = 1 << z
        while True:
            new = vertices
            for b in subs(0):  # single pass through the selected edges below
                h = old
                while h:
                    f = h & -h
                    ab = ends[f.bit_length()-1]
                    if ab & new:
                        new |= ab
                    h ^= f
            if new == vertices:
                break
            vertices = new
        comp.append(vertices)
    cl[s] = cl[old] | E[comp[0] | comp[1]]

# Packed graphic flag f-vectors. A lane can even hold the sum over all
# 2^18 graphs: each graph has at most 9!8!/2^8 maximal chains.
lane = 48
lm = (1 << lane)-1
gv, shifted = [0]*N, [0]*N
for s in range(N):
    if gv[s]:
        continue
    val = 1
    if s:
        t = (s-1) & s
        while t:
            if cl[t] & s == t:
                val += shifted[t]
            t = (t-1) & s
    w = val << (lane * (1 << (rk[s]-1))) if s else 0
    for l, h in edge_actions:
        t = l[s & V] | (h[s >> n] << n)
        gv[t], shifted[t] = val, w

# Exact Kronecker evaluation in X=p-2, Y=q-2. Degrees are <=8 in
# each variable. Leave 160 bits for each signed coefficient.
D = 1 << 160
p, q = 2+D, 2+D**9

def typ(s):
    return (rk[s], pop(cl[s] >> n), pop(s >> n),
            pop(cl[s] & V), pop(s & V))

@cache
def weight(t, mb, ab, mr, ar):
    if t == 8:  # Both induced color graphs are full 9-cycles.
        def cycle(x, a):
            d = 9-a
            return ((x-1)**d + (-1)**d*(x-1)) // x
        return cycle(p, ab)*cycle(q, ar)
    return p**(t-mb)*(p-1)**(mb-ab)*q**(t-mr)*(q-1)**(mr-ar)

def width(r):
    return 1 << max(0, r-1)

balanced = {}
for a in vr:
    bytype = Counter()
    for s in subs(E[a]):
        bytype[typ(s)] += gv[s]
    ranks = {}
    for key, packed in bytype.items():
        t = key[0]
        dest = ranks.setdefault(t, [0]*width(t))
        w = weight(*key)
        if w:
            for j in range(len(dest)):
                dest[j] += (packed & lm)*w
                packed >>= lane
    balanced[a] = ranks

# Independently enumerate actual normalized Z_2 x Z_2 potentials.
# red gains use bit 0; blue gains use bit 1. Connected potential
# assignments correspond one-to-one to actual connected balanced flats.
direct = Counter()
blockcount = [0]*512
for a in range(1, 512):
    vertices = [i for i in range(n) if (a >> i) & 1]
    subedges = [(j, u, v, 2 if j < n else 1)
                for j, (u, v) in enumerate(edges) if ends[j] & a == ends[j]]
    pots = [0]*n
    for vals in product(range(4), repeat=len(vertices)-1):
        for i, v in zip(vertices[1:], vals):
            pots[i] = v
        s = 0
        for j, u, v, forbidden in subedges:
            if not ((pots[v] ^ pots[u]) & forbidden):
                s |= 1 << j
        if rk[s] == len(vertices)-1:
            blockcount[a] += 1
            if s:
                direct[s] += 1
for s in range(1, N):
    if pop(support[s]) == rk[s]+1:
        assert direct[s] == weight(*typ(s)) % D, (s, direct[s], typ(s))

bparts = [[0]*10 for _ in range(512)]
bparts[0][0] = 1
for a in range(1, 512):
    first = a & -a
    for kl in subs(a ^ first):
        b = first | kl
        for j in range(pop(a ^ b)+1):
            bparts[a][j+1] += blockcount[b]*bparts[a ^ b][j]
direct_ranks = [sum(bparts[V ^ z][9-j] for z in range(512)) for j in range(10)]

@cache
def splits(a, b):
    # Rank-selected flags of a direct sum: split each rank increment
    # between the two factors, suppressing zero increments in each.
    t = a+b
    rows = []
    for mask in range(width(t)):
        cuts = [0]+[i for i in range(1,t) if mask & (1 << (i-1))]+[t]
        gaps = [v-u for u, v in zip(cuts, cuts[1:])]
        terms = Counter()
        for u in product(*(range(d+1) for d in gaps)):
            if sum(u) != a:
                continue
            l = r = i = j = 0
            for x, d in zip(u[:-1], gaps[:-1]):
                i += x
                j += d-x
                if 0 < i < a:
                    l |= 1 << (i-1)
                if 0 < j < b:
                    r |= 1 << (j-1)
            terms[l, r] += 1
        rows.append([(l, r, c) for (l, r), c in terms.items()])
    return rows

flag = {0: [1]}
for a in vr[1:]:
    rank = pop(a)
    out = [0]*width(rank)
    out[0] = 1
    pairs = Counter((vc[z], vc[a ^ z]) for z in subs(a) if z != a)
    for (z, c), copies in pairs.items():
        u = pop(z)
        F = flag[z]
        for b, B in balanced[c].items():
            t = u+b
            if not 0 < t < rank:
                continue
            offset = 1 << (t-1)
            if not u or not b:
                arr, scale = (B, copies) if not u else (F, copies*B[0])
                for i, val in enumerate(arr):
                    out[offset+i] += scale*val
            else:
                for i, row in enumerate(splits(u,b)):
                    out[offset+i] += copies*sum(m*F[l]*B[h] for l,h,m in row)
    flag[a] = out

f = flag[V]
computed_ranks = [1]+[f[1 << (j-1)] % D for j in range(1,9)]+[1]
assert direct_ranks == computed_ranks
print("Direct and symbolic rank counts at (2,2):", computed_ranks, flush=True)

beta = f.copy()
for i in range(8):
    for s in range(256):
        if s & (1 << i):
            beta[s] -= beta[s ^ (1 << i)]
encoded = [0]*5
for s in range(128):
    if not s & (s << 1):
        encoded[pop(s)] += beta[255 ^ s]

C = {}
for j, num in enumerate(encoded):
    for b in range(9):
        for a in range(9):
            c = (num+D//2) % D-D//2
            num = (num-c)//D
            if c:
                assert a+b <= 8
                C.setdefault((a,b),[0]*5)[j] = c
    assert num == 0
print("Nonzero bidegrees:", len(C), "max coefficient bits:",
      max(abs(x).bit_length() for v in C.values() for x in v))

def G(P,Q):
    return [sum(c[j]*(P-2)**a*(Q-2)**b for (a,b), c in C.items()) for j in range(5)]

def testval(c, A, B):
    return sum(c[j]*(-A)**j*B**(4-j) for j in range(5))

# A coefficientwise common sign at four intervening endpoints proves
# simple negative roots uniformly, not just for the sampled parameters.
for A,B in [(0,1),(1,32),(1,4),(1,1),(1,0)]:
    vals = [testval(c,A,B) for c in C.values()]
    print("endpoint", (A,B), "negative/zero/positive",
          (sum(x<0 for x in vals),sum(x==0 for x in vals),sum(x>0 for x in vals)),
          "constant bidegree value", testval(C[0,0],A,B))

t = sp.symbols("t")
for P,Q in [(2,2),(2,3),(3,2),(2,2**16),(2**16,2),(3**9,3),(3,3**9)]:
    g = G(P,Q)
    poly = sp.Poly.from_list(g[::-1], t)
    count = sum(mult*int(h.count_roots(-sp.oo,0)) for h,mult in poly.sqf_list()[1])
    print("p,q",P,Q,"gamma",g,"negative roots incl multiplicity",count,
          "discriminant sign",sp.sign(poly.discriminant()),
          "strict Newton",all(g[j]**2*comb(4,j-1)*comb(4,j+1) >
                              g[j-1]*g[j+1]*comb(4,j)**2 for j in (1,2,3)))
print("Coefficient table (p-2)^a(q-2)^b, gamma ascending:",
      sorted(C.items()))
```
