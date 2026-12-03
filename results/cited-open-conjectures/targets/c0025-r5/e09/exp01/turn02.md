```python
from fractions import Fraction
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

def table(p):
    return p.ljust(256, b"\0")

def cycles(p):
    seen = set()
    out = []
    for i in range(len(p)):
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            out.append(c)
    return sorted(out, key=lambda c: -len(c))

def shape(p):
    return tuple(map(len, cycles(p)))

def powers(p):
    one = bytes(range(len(p)))
    a, T = [one], table(p)
    while True:
        v = a[-1].translate(T)
        if v == one:
            return a
        a.append(v)

def chain(G, base):
    base, sg = G.schreier_sims_incremental(base=list(base))
    sg = [bytes(p.array_form) for p in sg]
    one = bytes(range(G.degree))
    levels = []
    for x in base:
        ts = {x: one}
        todo = [x]
        S = [table(g) for g in sg]
        for j in todo:
            for g in S:
                k = g[j]
                if k not in ts:
                    ts[k] = ts[j].translate(g)
                    todo.append(k)
        levels.append(ts)
        sg = [g for g in sg if g[x] == x]
        if all(g == one for g in sg):
            break
    n = 1
    for ts in levels:
        n *= len(ts)
    assert n == G.order()
    return levels

# Count h in G satisfying h(g(x)) = g^a(h(x)). Summing over units a
# counts N_G(<g>), so the resulting rational-class mass is exact.
def rational_class(G, p):
    N, one = int(G.order()), bytes(range(G.degree))
    P = powers(p)
    m = len(P)
    if m == 1:
        return N, [0], 1, True
    cs = cycles(p)
    base = [x for c in cs for x in c]
    length = {x: len(c) for c in cs for x in c}
    prev = {c[j]: c[j-1] for c in cs for j in range(1,len(c))}
    levels = chain(G, base)
    def count(q):
        tq = table(q)
        def walk(i,h):
            if i == len(levels):
                return int(p.translate(table(h)) == h.translate(tq))
            x, ts = base[i], levels[i]
            th = table(h)
            if x in prev:
                y = h.index(q[h[prev[x]]])
                return walk(i+1,ts[y].translate(th)) if y in ts else 0
            return sum(walk(i+1,t.translate(th)) for y,t in ts.items()
                       if length[h[y]] == length[x])
        return walk(0,one)
    counts = {a:count(P[a]) for a in range(1,m) if gcd(a,m)==1}
    z = counts[1]
    units = [a for a,v in counts.items() if v]
    assert z > 0 and all(v in (0,z) for v in counts.values())
    s,r = divmod(len(counts),len(units))
    assert not r and not N%z
    return z, units, s*(N//z), m-1 in units

def census(G, indices):
    N = int(G.order())
    rng = Random(8924325)
    trans = [[bytes(p.array_form) for p in t.values()] for t in G.basic_transversals]
    one = bytes(range(G.degree))
    rows = {}
    total = 0
    for iteration in range(100000):
        p = one
        for t in trans:
            p = rng.choice(t).translate(table(p))
        if shape(p) in rows:
            continue
        for q in powers(p):
            k = shape(q)
            if k not in rows:
                z, units, mass, real = rational_class(G,q)
                rows[k] = (z,mass,real)
                total += mass
                assert total <= N
        if total == N:
            break
    assert total == N, (G.degree,total,N,sorted(rows))
    records = sorted(rows.items(),key=lambda kv:(lcm(*kv[0]),kv[0]))
    print("M%d rational classes: (cycle lengths with multiplicities, ordinary centralizer,"
          " ordinary classes in orbit, inverse conjugate)" % G.degree)
    for k,(z,mass,real) in records:
        print(tuple((i,k.count(i)) for i in sorted(set(k))), z, mass//(N//z), int(real))
    C = sum(mass//(N//z) for z,mass,real in rows.values())
    print("Order, ordinary classes, rational classes:",N,C,len(records))
    for n in indices:
        h,r = divmod(N,n)
        assert not r
        D = sum(mass for k,(z,mass,real) in records if h % lcm(*k))
        print("Index, order-divisibility floor, strict violation still possible:",
              n,Fraction(D,N),325*D<89*N)
    return records

def mathieu(n):
    a = Permutation(list(range(1,23))+[0]+list(range(23,n)))
    b = Permutation([[i-1 for i in c] for c in [
        (3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)
    ]], size=n)
    gens = [a,b]
    if n==24:
        gens.append(Permutation([23]+[(-pow(x,-1,23))%23 for x in range(1,23)]+[0]))
    return PermutationGroup(gens)

for n,N,indices in [
    (23,10200960,(23,253,506,1288,1771,40320)),
    (24,244823040,(24,276,759,1288,1771,2024,3795,40320))
]:
    G = mathieu(n)
    assert G.order()==N
    census(G,indices)
```
