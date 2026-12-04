```python
from itertools import combinations, permutations, product
from math import prod

# Scalar circuit over F_2. No division gates, including at Pfaffian pivots.
class Circuit:
    def __init__(self, n):
        self.gates = [('C', 0, 0), ('C', 1, 0)] + [('X', i, 0) for i in range(n)]
        self.cache = {}

    def op(self, op, x, y):
        if x > y:
            x, y = y, x
        if op == '+':
            if x == 0: return y
            if x == y: return 0
        else:
            if x == 0: return 0
            if x == 1: return y
        key = (op, x, y)
        if key not in self.cache:
            self.cache[key] = len(self.gates)
            self.gates.append(key)
        return self.cache[key]

# Compute grade q of the graphic coset enumerator for syndrome b.
# An edge has two distinguishable ports even if both belong to the same vertex.
def graphic_grade(C, vertices, edges, tags, b, q):
    ports = [[] for _ in range(vertices)]
    for e, (u, v) in enumerate(edges):
        ports[u].append(2 * e)
        ports[v].append(2 * e + 1)
    N = 2 * len(edges)
    for v, ps in enumerate(ports):
        bv = (b >> v) & 1
        if not ps and bv: return 0
        if (len(ps) + bv) % 2:
            ps.append(N)
            N += 1
    if N % 2: return 0
    L = N // 2

    # Coefficients in F_2[z][(F_2)^t][T]/T^(L+1), indexed by (T-degree, grade).
    one = {(0, 0): 1}
    def accumulate(f, key, gate):
        s = C.op('+', f.get(key, 0), gate)
        if s: f[key] = s
        else: f.pop(key, None)

    def add(f, g):
        h = f.copy()
        for key, x in g.items():
            accumulate(h, key, x)
        return h

    def mul(f, g):
        h = {}
        for (i, a), x in f.items():
            for (j, b), y in g.items():
                if i + j <= L:
                    accumulate(h, (i + j, a ^ b), C.op('*', x, y))
        return h

    # Upper triangle of J + T*M, where J pairs consecutive vertices.
    M = [[{} for j in range(N)] for i in range(N)]
    for i in range(0, N, 2):
        M[i][i + 1] = one.copy()
    for ps in ports:
        for i, j in combinations(sorted(ps), 2):
            accumulate(M[i][j], (1, 0), 1)
    for e, tag in enumerate(tags):
        accumulate(M[2*e][2*e + 1], (1, tag), e + 2)

    pf = one
    for k in range(0, N, 2):
        pivot = M[k][k + 1]
        tail = add(one, pivot)
        assert all(i > 0 for i, a in tail)
        inv = term = one
        for _ in range(L):
            term = mul(term, tail)
            if not term: break
            inv = add(inv, term)
        pf = mul(pf, pivot)
        for i in range(k + 2, N):
            x = mul(inv, M[k][i])
            y = mul(inv, M[k + 1][i])
            for j in range(i + 1, N):
                M[i][j] = add(M[i][j], add(mul(x, M[k + 1][j]), mul(y, M[k][j])))
    return pf.get((L, q), 0)

def compile_enum(vertices, edges, tags, A, b):
    C = Circuit(len(edges))
    shifts = [0]
    for a in A:
        shifts += [s ^ a for s in shifts]
    out = 0
    for q, shift in enumerate(shifts):
        out = C.op('+', out, graphic_grade(C, vertices, edges, tags, b ^ shift, q))
    return C, out, shifts

# Exact symbolic check, not evaluation at field points: encode an exponent vector
# by the integer product of distinct variable-primes raised to those exponents.
primes = [2, 3, 5, 7, 11, 13, 17, 19]
def polynomial(C, out):
    need = {out}
    for i in range(out, -1, -1):
        if i not in need: continue
        op, x, y = C.gates[i]
        if op in ('+', '*'):
            need.update((x, y))
    vals = {}
    for i in sorted(need):
        op, x, y = C.gates[i]
        if op == 'C':
            h = {1} if x else set()
        elif op == 'X':
            h = {primes[x]}
        elif op == '+':
            h = vals[x] ^ vals[y]
        else:
            h = set()
            for a in vals[x]:
                for b in vals[y]:
                    p = a * b
                    if p in h: h.remove(p)
                    else: h.add(p)
        vals[i] = h
    return vals[out]

def check(vertices, edges, tags, A, b):
    C, out, shifts = compile_enum(vertices, edges, tags, A, b)
    got = polynomial(C, out)
    direct = set()
    for mask in range(1 << len(edges)):
        s, mon = 0, 1
        for i, (u, v) in enumerate(edges):
            if (mask >> i) & 1:
                s ^= (1 << u) ^ (1 << v) ^ shifts[tags[i]]
                mon *= primes[i]
        if s == b:
            direct.add(mon)
    assert got == direct, (vertices, edges, tags, A, b, got ^ direct)
    return got, len(C.gates)

edges = [(0, 0), (0, 1), (0, 1), (1, 2), (0, 2)]
for tags, A in [([0]*5, []), ([1, 1, 0, 1, 0], [1]),
                ([3, 1, 2, 1, 0], [1, 6])]:
    for b in range(8):
        check(3, edges, tags, A, b)
print("24 loop/parallel-edge/syndrome cases: exact symbolic equality")

for m in (1, 2):
    triples = list(product(range(m), repeat=3))
    edges = [(i, m+j) for i, j, k in triples]
    tags = [1 << k for i, j, k in triples]
    A = [1 << (2*m+k) for k in range(m)]
    got, gates = check(3*m, edges, tags, A, (1 << (3*m))-1)
    layer = {a for a in got if sum(a % p == 0 for p in primes) == m}
    matchings = {prod(primes[(i*m + s[i])*m + t[i]] for i in range(m))
                 for s in permutations(range(m)) for t in permutations(range(m))}
    assert layer == matchings
    print(f"complete m={m}, t={m}: {gates} scalar gates, "
          f"{len(got)} coset monomials, {len(layer)} in the matching layer")
```
