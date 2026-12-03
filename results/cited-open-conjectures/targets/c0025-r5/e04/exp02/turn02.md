```python
from fractions import Fraction
from math import gcd, prod
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form as hnf

I = sp.eye(6)
A = 2*I
for i,j in [(1,3),(3,4),(4,5),(5,6),(2,4)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
alpha = [tuple(map(int,A[:,i])) for i in range(6)]
S = [I-A[:,i]*I[i,:] for i in range(6)]

def orbit(v):
    seen, todo = {v}, [v]
    for x in todo:
        for i,r in enumerate(alpha):
            y = tuple(a-x[i]*b for a,b in zip(x,r))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return sorted(seen)

V = orbit((1,0,0,0,0,0))
R = [r for r in orbit(alpha[0]) if r > (0,)*6]
vi = {v:i for i,v in enumerate(V)}
ri = {r:i for i,r in enumerate(R)}
assert (len(V),len(R)) == (27,36)
edges = [[(i,vi[u]) for i,v in enumerate(V)
          if (u := tuple(a+b for a,b in zip(v,r))) in vi] for r in R]
assert all(len(e) == 6 for e in edges)

# The other 16 Weyl classes already fix a weight, so N_w=0 for every q.
# Columns: representative, Weyl centralizer order, directly enumerated N_w at 2.
reps = [
    ("6531",108,36), ("64321",10,60), ("65321",36,108),
    ("65431",12,60), ("654321",12,90), ("64524321",9,72),
    ("564543241321",72,54), ("65432454324321",36,180),
    ("654324565413245413241321",648,270),
]
assert sum(Fraction(1,c) for _,c,_ in reps) == Fraction(371,810)
qs = sorted({int(p)**k for p in sp.primerange(2,256) for k in range(1,8)
             if int(p)**k < 256})
char2 = [2**k for k in range(1,8)]
delta = {q:Fraction(0) for q in qs}
counts = {q:[] for q in char2}

def index(B,L):
    H = hnf(B.row_join(L))
    return prod(int(H[i,i]) for i in range(6))

for word,c,control in reps:
    w = I
    for ch in word:
        w = w*S[int(ch)-1]
    p = [vi[tuple(w*sp.Matrix(v))] for v in V]
    assert all(i != j for i,j in enumerate(p))
    root_perm = []
    for r in R:
        s = tuple(w*sp.Matrix(r))
        root_perm.append(ri[s if s > (0,)*6 else tuple(-x for x in s)])
    cycles, seen = [], set()
    for j in range(36):
        if j in seen:
            continue
        cyc = []
        while j not in seen:
            seen.add(j)
            cyc.append(j)
            j = root_perm[j]
        cycles.append(cyc)

    # Vanishing is constant on each cycle. Keep integral sublattices,
    # not rational spans: saturation would lose torsion on singular strata.
    lattices = {sp.ImmutableMatrix(sp.zeros(6,0)):0}
    for k,cyc in enumerate(cycles):
        J = hnf(sp.Matrix.hstack(*(sp.Matrix(R[j]) for j in cyc)))
        nxt = lattices.copy()
        for L,m in lattices.items():
            K = sp.ImmutableMatrix(hnf(L.row_join(J)))
            nxt[K] = nxt.get(K,0) | m | (1<<k)
        lattices = nxt
    # m is the union of all subsets generating L, hence records exactly
    # the cycles contained in L. Inclusion of lattices is mask inclusion.
    data = sorted(((m,L) for L,m in lattices.items()),key=lambda z:z[0].bit_count())
    assert len({m for m,L in data}) == len(data)
    subs, flags, coef = [], [], []
    for j,(m,L) in enumerate(data):
        below = [i for i in range(j) if data[i][0] & m == data[i][0]]
        subs.append(below)
        parent = list(range(27))
        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        for k,cyc in enumerate(cycles):
            if m & (1<<k):
                for h in cyc:
                    for a,b in edges[h]:
                        parent[find(a)] = find(b)
        flag = int(all(find(i) != find(p[i]) for i in range(27)))
        flags.append(flag)
        coef.append(flag-sum(coef[i] for i in below))

    active = [(a,L) for a,(_,L) in zip(coef,data) if a]
    for q in qs:
        B = q*I-w
        d = abs(int(B.det()))
        if q in counts:
            # Descending subtraction gives counts with precisely each
            # vanishing-root set, including unrealizable sets (count zero).
            indices = [index(B,L) for _,L in data]
            exact = indices.copy()
            for j in reversed(range(len(data))):
                for i in subs[j]:
                    exact[i] -= exact[j]
            assert min(exact) >= 0 and sum(exact) == d
            N = sum(a*b for a,b in zip(flags,exact))
            assert N == sum(a*b for a,b in zip(coef,indices))
            counts[q].append(N)
            if q == 2:
                assert N == control
        else:
            # Transpose of the same subtraction, skipping zero coefficients.
            N = sum(a*index(B,L) for a,L in active)
        assert 0 <= N <= d
        delta[q] += Fraction(N,c*d)
    print("word, root cycles, distinct lattices, nonzero coefficients:",
          word,len(cycles),len(data),len(active),flush=True)

def size(q):
    return q**36*prod(q**i-1 for i in (2,5,6,8,9,12))//gcd(3,q-1)

assert delta[2] == Fraction(109708076,272449359)
for q in qs:
    assert (size(q)*delta[q]).denominator == 1
for q in char2:
    D = int(size(q)*delta[q])
    print("q, N_w in representative order, delta, D, 325D-89|G|:",
          q,counts[q],delta[q],D,325*D-89*size(q))

for label,params in [("all",qs),("odd",[q for q in qs if q%2]),
                     ("char2",char2)]:
    m = min(params,key=delta.get)
    drops = [(a,b) for a,b in zip(params,params[1:]) if delta[b] <= delta[a]]
    print(label,"number tested:",len(params),"minimum (q,delta):",m,delta[m],
          "nonincreasing adjacent pairs:",drops)
print("violations:",[(q,delta[q]) for q in qs if 325*delta[q] < 89])
print("regular-element lower bound at 256:",
      Fraction(371,810)*(1-Fraction(72,255)))
```
