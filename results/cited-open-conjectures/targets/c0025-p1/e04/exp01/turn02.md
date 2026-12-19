```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, lcm, prod
from sympy import factorint

target = Fraction(89, 325)

def matching_bound(size, grows, hrows):
    # Match the heaviest ambient classes first. Matchable sets of ambient
    # classes form a transversal matroid, so this greedy algorithm is exact.
    H = defaultdict(list)
    for m, c in hrows:
        H[m].append(c)
    owner = {}
    def augment(i, seen):
        m, c = grows[i]
        for j, ch in enumerate(H[m]):
            h = (m, j)
            if c % ch or h in seen:
                continue
            seen.add(h)
            if h not in owner or augment(owner[h], seen):
                owner[h] = i
                return True
        return False
    missed = sum(size // grows[i][1]
                 for i in sorted(range(len(grows),), key=lambda i: grows[i][1])
                 if not augment(i, set()))
    return Fraction(missed, size)

def expand(table):
    return [(order, c) for order, c, copies in table.values() for _ in range(copies)]

def check(size, rows):
    assert all(size % c == 0 and c % m == 0 for m, c in rows)
    assert sum(size // c for m, c in rows) == size

def rank3(q, p, eps):
    # The eigenvalue Frobenius is a -> eps*q*a on additive root exponents.
    b, F = q-eps, eps*q
    z = gcd(3, b)
    N = lcm(q*q-1, q*q+eps*q+1)
    def cyclic(t):
        assert N % t == 0
        return range(0, N, N//t)
    def variants(parts):
        return {tuple(sorted(((a+t) % N, part) for a, part in parts))
                for t in cyclic(z)}
    def key(parts):
        return min(variants(parts))
    def insert(table, parts, full_c, split, det_index):
        v = variants(parts)
        k = min(v)
        if k in table:
            return
        t = z // len(v)
        # A split special class in dimension three has just one size-3
        # Jordan block, so no nontrivial scalar can stabilize its full class.
        assert t == 1 or split == 1
        num = full_c * split * t
        assert num % (det_index*z) == 0
        centralizer = num // (det_index*z)
        a0 = k[0][0]
        semisimple = lcm(N//gcd(N, z*a0),
                         *(N//gcd(N, a-a0) for a, _ in k))
        u = 1
        while u < max(max(part) for _, part in k):
            u *= p
        table[k] = (u*semisimple, centralizer, split)

    G = {}
    size = q**3*(q*q-1)*(q**3-eps)//z
    one = (1,)
    lin = list(cyclic(b))
    def g(parts, full_c, split=1):
        insert(G, parts, full_c, split, b)
    for a in lin:
        c = (-2*a) % N
        if c == a:
            g([(a,(1,1,1))], size*z*b)
            g([(a,(2,1))], q**3*b*b)
            g([(a,(3,))], q*q*b, z)
        else:
            g([(a,(1,1)),(c,one)], q*b*b*(q*q-1))
            g([(a,(2,)),(c,one)], q*b*b)
    for a, d in combinations(lin, 2):
        c = (-a-d) % N
        if d < c:
            g([(a,one),(d,one),(c,one)], b**3)
    for a in cyclic(q*q-1):
        d = F*a % N
        if a < d:
            g([(a,one),(d,one),((-a-d)%N,one)], (q*q-1)*b)
    for a in cyclic(q*q+eps*q+1):
        d, c = F*a % N, F*F*a % N
        if a < min(d,c):
            g([(a,one),(d,one),(c,one)], q**3-eps)
    grows = expand(G)
    check(size, grows)

    def evaluate(label, hsize, hrows, hit=None):
        check(hsize, hrows)
        assert size % hsize == 0
        lo = matching_bound(size, grows, hrows)
        if hit is None:
            return label, q, eps, size//hsize, lo, None, None
        missing = Counter()
        for k, (m,c,s) in G.items():
            n = s - hit.get(k, 0)
            assert n >= 0
            if n:
                missing[m,c] += n
        exact = sum((Fraction(n,c) for (m,c),n in missing.items()), Fraction())
        assert lo <= exact
        return label, q, eps, size//hsize, lo, exact, sorted(
            (m,n,c) for (m,c),n in missing.items())

    results = []
    if eps == -1:
        # H = GU2(q)/mu_z, embedded by A -> diag(A,det(A)^-1).
        H = {}
        full = q*b*(q*q-1)
        for a in lin:
            insert(H, [(a,(1,1))], full, 1, 1)
            insert(H, [(a,(2,))], q*b, 1, 1)
        for a,d in combinations(lin,2):
            insert(H, [(a,one),(d,one)], b*b, 1, 1)
        for a in cyclic(q*q-1):
            d = F*a % N
            if a < d:
                insert(H, [(a,one),(d,one)], q*q-1, 1, 1)
        hit = {}
        for hk, (m,ch,_) in H.items():
            parts = dict(hk)
            c = -sum(a*sum(part) for a,part in hk) % N
            parts[c] = tuple(sorted(parts.get(c,()) + one, reverse=True))
            k = key(parts.items())
            mg, cg, s = G[k]
            assert m == mg and cg % ch == 0 and s == 1
            hit[k] = 1
        results.append(evaluate("nonsingular line", full//z, expand(H), hit))

    if p != 2:
        # SO3(q) = PGL2(q), acting in its determinant-one 3D representation.
        # Semisimple spectra are (1,a,a^-1); the single unipotent PGL2
        # class has Jordan block J3, so hits just one class even if J3 splits.
        hsize = q*(q*q-1)
        hrows = [(1,hsize),(p,q)]
        hit = {key([(0,(1,1,1))]):1, key([(0,(3,))]):1}
        for t in (q-1,q+1):
            for j in range(1, t//2+1):
                a = (N//t)*j
                k = key([(v,(1,)*n) for v,n in Counter([0,a,(-a)%N]).items()])
                m, c, s = G[k]
                ch = t*(2 if 2*j == t else 1)
                assert m == t//gcd(t,j) and c % ch == 0 and s == 1
                hrows.append((m,ch))
                hit[k] = 1
        results.append(evaluate("conic PGL2", hsize, hrows, hit))

    # Additional listed exceptional maximal subgroups; do not assume any
    # fusion from an abstract table when only the matching is available.
    l27 = [(1,168),(2,8),(3,3),(4,4),(7,7),(7,7)]
    if (q,eps) in ((4,1),(3,-1)):
        results.append(evaluate("L2(7)",168,l27))
    n = {(4,1):6,(5,-1):7}.get((q,eps))
    if n:
        def partitions(rem, low=1):
            if rem == 0:
                yield ()
            for j in range(low,rem+1):
                for rest in partitions(rem-j,j):
                    yield (j,)+rest
        hrows = []
        for part in partitions(n):
            if (n-len(part)) % 2:
                continue
            mult = Counter(part)
            cs = prod(d**a*factorial(a) for d,a in mult.items())
            s = 2 if all(d%2 and a==1 for d,a in mult.items()) else 1
            hrows += [(lcm(*part), cs*s//2)]*s
        results.append(evaluate(f"A{n}",factorial(n)//2,hrows))
    return results

rows = []
for q in range(3, 65):
    factors = factorint(q)
    if len(factors) == 1:
        p = int(next(iter(factors)))
        for eps in (1,-1):
            rows.extend(rank3(q,p,eps))

for label in ("conic PGL2","nonsingular line"):
    group = [r for r in rows if r[0] == label]
    print(label, "pairs",len(group), "excluded by matching",sum(r[4]>=target for r in group),
          "excluded by actual fusion",sum(r[5]>=target for r in group),
          "strict violations",sum(r[5]<target for r in group))
    for _,q,eps,index,lo,exact,missing in sorted(group,key=lambda r:r[5])[:2]:
        print(" ", "PSL3" if eps==1 else "PSU3",q,"index",index,
              "matching",lo,"exact",exact, "missing (order,multiplicity,centralizer)",missing)
for label,q,eps,index,lo,_,_ in (r for r in rows if r[5] is None):
    print("exceptional subgroup:", "PSL3" if eps==1 else "PSU3",q,label,
          "index",index,"matching lower bound",lo,
          "EXCLUDED" if lo>=target else "UNRESOLVED")
```
