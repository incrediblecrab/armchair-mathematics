```python
from collections import defaultdict, deque, Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

# Construct M24 from the extended binary Golay code, without an ATLAS table.
n = 24
I = bytes(range(n))
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
code = [0]
for j in range(12):
    code += [w ^ (poly << j) for w in code]
code = {w | ((w.bit_count() & 1) << 23) for w in code}
octads = {w for w in code if w.bit_count() == 8}
assert len(code) == 4096 and len(octads) == 759
O = min(octads)
outside = [i for i in I if not (O >> i) & 1]
planes = defaultdict(list)
for w in octads:
    if (w & O).bit_count() == 4:
        planes[w & O].append(w & ~O)
parallelisms = sorted({tuple(sorted(v)) for v in planes.values()})
assert len(parallelisms) == 35 and all(len(v) == 4 for v in parallelisms)
def signature(a,b):
    return tuple(any((w >> a) & (w >> b) & 1 for w in part)
                 for part in parallelisms)
a,b = outside[:2]
lookup = {signature(b,j):j for j in outside}
assert len(lookup) == 16
tr = bytes(lookup[signature(a,j)] if j in outside else j for j in I)
shift = bytes([(j+1)%23 for j in range(23)] + [23])
inv = bytes([23] + [(-pow(j,-1,23))%23 for j in range(1,23)] + [0])
def imagemask(p,w):
    out = 0
    while w:
        v = w & -w
        out |= 1 << p[v.bit_length()-1]
        w ^= v
    return out
gens = [shift,inv,tr]
assert all({imagemask(p,w) for w in octads} == octads for p in gens)
G24 = PermutationGroup([Permutation(list(p)) for p in gens])
G23 = G24.stabilizer(23)
G22 = G23.stabilizer(22)
print("Generator images, zero-based:", [list(g) for g in gens], flush=True)

def cycles(x):
    todo = set(I)
    out = []
    while todo:
        a = min(todo)
        c = []
        while a in todo:
            todo.remove(a)
            c.append(a)
            a = x[a]
        out.append(c)
    return sorted(out, key=lambda c: -len(c))
def shape(x):
    return tuple(sorted(map(len,cycles(x))))
def tab(p):
    return p + bytes(range(n,256))
def power(p,e):
    return bytes(nextval for nextval in power_images(p,e))
def power_images(p,e):
    v = list(I)
    for c in cycles(p):
        for j,a in enumerate(c):
            v[a] = c[(j+e)%len(c)]
    return v

# Transversals adapted to whole cycles: after choosing the first image
# in a cycle all following images are forced by t*x = y*t.
def chain(K,x):
    seq = [(u, c[j-1] if j else -1) for c in cycles(x) for j,u in enumerate(c)]
    base,sg = K.schreier_sims_incremental(base=[u for u,_ in seq])
    strong = [bytes(g.array_form) for g in sg]
    stages = []
    prod = 1
    for u,prev in seq:
        if not strong or all(g == I for g in strong):
            break
        trans = {u:I}
        q = deque([u])
        tables = list(map(tab,strong))
        while q:
            k = q.popleft()
            for g,tg in zip(strong,tables):
                v = g[k]
                if v not in trans:
                    trans[v] = trans[k].translate(tg)
                    q.append(v)
        stages.append((u,prev,trans))
        prod *= len(trans)
        strong = [g for g in strong if g[u] == u]
    assert prod == K.order()
    return stages

def transport(x,stages,y,just_one=False):
    ty = tab(y)
    def rec(j,t):
        tt = tab(t)
        if j == len(stages):
            return int(x.translate(tt) == t.translate(ty))
        u,prev,trans = stages[j]
        if prev < 0:
            choices = trans.values()
        else:
            required = y[t[prev]]
            h = trans.get(t.index(required))
            if h is None:
                return 0
            choices = (h,)
        ans = 0
        for h in choices:
            ans += rec(j+1,h.translate(tt))
            if just_one and ans:
                return 1
        return ans
    return rec(0,I)

rng = Random(20261202)
for m,K,expected in [(22,G22,443520),(23,G23,10200960),(24,G24,244823040)]:
    N = int(K.order())
    assert N == expected
    # Uniform samples only propose representatives; the exact mass sum
    # certifies exhaustiveness, independent of sampling.
    samples = defaultdict(list)
    for j in range(1800):
        p = I if j == 0 else bytes(K.coset_unrank(rng.randrange(N)).array_form)
        samples[shape(p)].append(p)
    reps = defaultdict(list)
    rows = []
    def add(x):
        c = shape(x)
        d = lcm(*c)
        if d == 1:
            rows.append((c,1,N,1))
            return
        S = chain(K,x)
        units = [e for e in range(1,d) if gcd(e,d) == 1]
        cent = transport(x,S,x)
        induced = sum(transport(x,S,power(x,e),True) for e in units)
        norm = cent*induced
        assert N % norm == 0 and induced and len(units)%induced == 0
        reps[c].append((x,S,units))
        rows.append((c,d,norm,(N//norm)*len(units)))
    for c,items in sorted(samples.items()):
        add(items[0])
    mass = sum(row[3] for row in rows)
    if mass < N:
        for c,items in samples.items():
            if c == (1,)*n:
                continue
            for y in items[1:]:
                if not any(any(transport(x,S,power(y,e),True) for e in units)
                           for x,S,units in reps[c]):
                    add(y)
                    mass = sum(row[3] for row in rows)
                    if mass == N:
                        break
            if mass == N:
                break
    assert sum(row[3] for row in rows) == N, (m,N,rows)
    ambient = [(c[m and 24-m:],d,norm,count) for c,d,norm,count in rows]
    print(f"\nM{m} rational classes (natural cycles, order, cyclic normalizer, generator mass in elements):",
          sorted(ambient,key=lambda r:(r[1],r[0])), flush=True)
    for k in range(1,m//2+1):
        D = 0
        for c,d,norm,count in ambient:
            sums = 1
            for v in c:
                sums |= sums << v
            if not ((sums >> k)&1):
                D += count
        print("all k-subset orbits:",m,k,"D>=",D,"delta>=",Fraction(D,N),
              "margin>=",325*D-89*N)
    print("order sieve, grouped by possible stabilizer order:")
    byorder = Counter()
    for c,d,norm,count in ambient:
        byorder[d] += count
    for h in sorted({v for v in
                     [7920,95040,443520,10200960,20160,40320,322560,21504,
                      5760,11520,1344,2688,2520,720,660,253,6072,13824,
                      120960,190080,887040,244800,126,960,1920,384,1008]
                     if N%v == 0 and v<N},reverse=True):
        D = sum(count for d,count in byorder.items() if h%d)
        print(h,Fraction(D,N),"pass" if 325*D>=89*N else "needs more")
```
