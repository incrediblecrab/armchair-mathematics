```python
from itertools import combinations_with_replacement
from math import lcm
from sympy import Matrix

def mask(points):
    return sum(1 << x for x in points)

def subsets(a):
    s = a
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & a

def clique_test(pool, W, target):
    adj = [mask(j for j, y in enumerate(pool) if j != i and W[x] & W[y])
           for i, x in enumerate(pool)]
    nodes = 0

    def coloring(P):
        order, colors, c = [], [], 0
        while P:
            c += 1
            available = P
            while available:
                b = available & -available
                i = b.bit_length() - 1
                order.append(i)
                colors.append(c)
                P ^= b
                available = (available ^ b) & ~adj[i]
        return order, colors

    def search(P, Q):
        nonlocal nodes
        nodes += 1
        if len(Q) == target:
            return Q
        order, colors = coloring(P)
        for i, c in zip(reversed(order), reversed(colors)):
            if len(Q) + c < target:
                break
            found = search(P & adj[i], Q + [i])
            if found is not None:
                return found
            P ^= 1 << i
        return None

    P = (1 << len(pool)) - 1
    found = search(P, [])
    return (None if found is None else [pool[i] for i in found],
            coloring(P)[1][-1], nodes)

p = 11
full = (1 << p) - 1
for D in [(0,1,2,3,4,5,6), (0,1,2,3,6,7,8), (0,1,2,4,5,8,9)]:
    blocks = [mask((x+t) % p for x in D) for t in range(p)]
    W = {}
    for t, block in enumerate(blocks):
        for x in subsets(block):
            W[x] = W.get(x, 0) | (1 << t)
    pools = set()
    for x in subsets(blocks[0]):
        w = W[x]
        m = w.bit_count()
        if x and m >= 3:
            pool = tuple(sorted(y for y, v in W.items() if v.bit_count() >= m and v & w))
            if len(pool) > 128:
                pools.add(pool)
    summary = []
    for pool in sorted(pools):
        win, colors, nodes = clique_test(pool, W, 129)
        if win is not None:
            maxima = sorted(x for x in win if not any(x != y and x & y == x for y in win))
            witnesses = [(x,y,(W[x] & W[y] & -(W[x] & W[y])).bit_length()-1)
                         for i,x in enumerate(maxima) for y in maxima[i:]]
            closure = set().union(*(set(subsets(x)) for x in maxima))
            print("WIN: p,D,maximal hole masks,pair shifts,closure size",
                  p,D,maxima,witnesses,len(closure))
            raise SystemExit
        summary.append((len(pool), colors, nodes))
    a, b = next((a,b) for a in range(1,p) for b in range(p)
                if {(a*i+b) % p for i in range(7)} == set(D))
    generators = [mask(a*i % p for i in range(p) if g >> i & 1)
                  for g in (1809,290,580,1160)]
    span = [0]
    for g in generators:
        span += [s ^ g for s in span]
    assert len(set(span)) == 16
    hits = min((s & (full ^ block)).bit_count() for s in span[1:] for block in blocks)
    assert hits > 0
    print("p=11 D, affine interval (a,b), coset generators, minimum hit:",
          D,(a,b),generators,hits)
    print("unresolved pools: (size, proper-color bound, search nodes):", sorted(summary))

# First prime above the cutoff; sums such as 36+36+37 wrap modulo 109.
p = 109
D = (0,1,2,36,37,73,74)
edges = [[int(x == (y+1) % p) - int(x == y) for x in D]
         for y in D if (y+1) % p in D]
rows = [[v-a for v,a in zip(e,edges[0])] for e in edges[1:4]]
first = {}
for triple in combinations_with_replacement(range(7),3):
    s = sum(D[i] for i in triple) % p
    v = [triple.count(i) for i in range(7)]
    if s in first:
        rows.append([x-y for x,y in zip(v,first[s])])
    else:
        first[s] = v
A = Matrix(rows)
indices = list(A.T.rref()[1])
R = A[indices,:]
assert indices[:3] == [0,1,2]
piv = list(R.rref()[1])
free = [i for i in range(7) if i not in piv]
M = R[:,piv]
delta = int(M.det())
assert 0 < abs(delta) <= 4*3**(len(piv)-3) and delta % p
rational = list(D)
for i,x in zip(piv, -M.inv()*R[:,free]*Matrix([D[j] for j in free])):
    rational[i] = x
den = lcm(*(int(getattr(x, "q", 1)) for x in rational))
scale = den * pow(den, -1, p)
lift = [int(x*scale) for x in rational]
assert A * Matrix(lift) == Matrix.zeros(A.rows,1)
assert [x % p for x in lift] == list(D)

F = {}
for i in range(7):
    for j in range(7):
        x, z = (D[i]-D[j]) % p, lift[i]-lift[j]
        assert F.setdefault(x,z) == z
assert len(set(F.values())) == len(F)
spans, col = {}, {}
for x in sorted(F, key=F.get):
    ts = [F[x]-a for a in lift]
    forbidden = set().union(*(spans.get(t,{0}) for t in ts))
    c = next(c for c in range(128) if c not in forbidden)
    col[x] = c
    for t in ts:
        old = spans.get(t,{0})
        spans[t] = old | {q ^ c for q in old}

trace_count = xor_checks = 0
for t in range(p):
    trace = [(x,i) for i,d in enumerate(D) if (x := (d+t) % p) in F]
    if trace:
        assert len({F[x]-lift[i] for x,i in trace}) == 1
        trace_count += 1
        sums = [0]
        for x,i in trace:
            sums += [u ^ col[x] for u in sums]
        assert len(set(sums)) == 1 << len(trace)
        xor_checks += len(sums)-1
print("transfer example: p,D,rank,pivot determinant,lift:",p,D,len(piv),delta,lift)
print("|K|, nonempty traces, nonempty subset XOR checks:",len(F),trace_count,xor_checks)
print("columns (residue, seven-bit column):",sorted(col.items()))
```
