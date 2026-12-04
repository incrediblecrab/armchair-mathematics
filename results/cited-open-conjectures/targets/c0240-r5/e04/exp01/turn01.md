```python
from functools import lru_cache
from math import gcd
from random import Random
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 265

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m ^= u

def rotations(n, m):
    full = (1 << n) - 1
    for _ in range(n):
        yield m
        m = ((m << 1) & full) | (m >> (n - 1))

def classes(n):
    full = (1 << n) - 1
    seen = bytearray(1 << n)
    perms = [[1 << (u*i % n) for i in range(n)]
             for u in range(n) if gcd(u, n) == 1]
    for raw in range(1 << n):
        if seen[raw]:
            continue
        ix = list(bits(raw))
        orb = set()
        for perm in perms:
            orb.update(rotations(n, sum(perm[i] for i in ix)))
        joint = orb | {full ^ x for x in orb}
        for x in joint:
            seen[x] = 1
        b = raw if 2*len(ix) <= n else full ^ max(orb)
        yield raw, b, len(joint)

def verify(n, b, cols):
    r = b.bit_count()
    assert len(cols) == n and all(0 <= v < (1 << r) for v in cols)
    for t in rotations(n, b):
        piv = [0]*r
        for i in bits(t):
            v = cols[i]
            while v and piv[v.bit_length()-1]:
                v ^= piv[v.bit_length()-1]
            assert v, (n, hex(b), hex(t), cols)
            piv[v.bit_length()-1] = v

@lru_cache(None)
def tables(r):
    q = 1 << r
    universe = (1 << q) - 2
    ones = [0]*q
    for j in range(r):
        u = 1 << j
        ones[u] = sum(1 << x for x in range(q) if x & u)
        for z in range(1, u):
            ones[u+z] = ones[u] ^ ones[z]
    cut = [(1 << (1 << j)) - 1 for j in range(r)]

    # H encodes the nonzero normals orthogonal to the columns assigned
    # in one translate. The legal next labels are those hit by a normal.
    @lru_cache(12000)
    def legal(H):
        if not H:
            return 0
        v = H.bit_length()-1
        return ones[v] | legal(H & cut[v.bit_length()-1])
    return universe, ones, legal

def labels(n, b):
    r = b.bit_count()
    if not r:
        return [0]*n
    U, ones, legal = tables(r)
    rng = Random((1 << n) + b)
    edges = list(dict.fromkeys(rotations(n, b)))
    incident = [[j for j, e in enumerate(edges) if (e >> i) & 1]
                for i in range(n)]
    base = [U]*len(edges)
    cols = [0]*n
    for j, i in enumerate(bits(b)):
        cols[i] = 1 << j
        for e in incident[i]:
            base[e] &= ~ones[1 << j]
    free = tuple(i for i in range(n) if not (b >> i) & 1)

    class Restart(Exception):
        pass

    def dfs(H, left):
        nonlocal budget
        if not left:
            return True
        budget -= 1
        if budget < 0:
            raise Restart
        domains = [legal(h) for h in H]
        best = (1 << r) + 1
        for i in left:
            d = U
            for e in incident[i]:
                d &= domains[e]
            k = d.bit_count()
            if not k:
                return False
            if k < best:
                best, col, choices = k, i, d
        rest = tuple(i for i in left if i != col)
        while choices:
            tail = choices >> (s := rng.randrange(1 << r))
            if tail:
                v = s + (tail & -tail).bit_length()-1
            else:
                v = (choices & -choices).bit_length()-1
            choices ^= 1 << v
            cols[col] = v
            new = H.copy()
            for e in incident[col]:
                new[e] &= ~ones[v]
            if dfs(new, rest):
                return True
        return False

    for budget in (50, 100, 250):
        try:
            if dfs(base, free):
                return cols
            break  # Fully exhausted; still require independent SAT confirmation.
        except Restart:
            pass
    return None

def inverse_sat(n, b):
    pivot = list(bits(b))
    r = len(pivot)
    outside = list(bits(((1 << n)-1) ^ b))
    nv = 0
    cnf = []

    def fresh():
        nonlocal nv
        nv += 1
        return nv

    A = {(i, j): fresh() for i in range(r) for j in outside}

    def product(x, y):
        z = fresh()
        cnf.extend([[-z, x], [-z, y], [z, -x, -y]])
        return z

    def xor(x, y):
        z = fresh()
        cnf.extend([[x, y, -z], [-x, -y, -z], [x, -y, z], [-x, y, z]])
        return z

    for e in sorted(set(rotations(n, b)) - {b}):
        rows = [i for i, p in enumerate(pivot) if not (e >> p) & 1]
        js = list(bits(e & ~b))
        s = len(js)
        assert s == len(rows) and s > 0
        if s == 1:
            cnf.append([A[rows[0], js[0]]])
            continue
        # The pinned identity columns reduce this minor to A[rows,js].
        inv = [[fresh() for _ in range(s)] for _ in range(s)]
        for i, row in enumerate(rows):
            for j in range(s):
                terms = [product(A[row, col], inv[h][j])
                         for h, col in enumerate(js)]
                p = terms[0]
                for term in terms[1:]:
                    p = xor(p, term)
                cnf.append([p if i == j else -p])
    with Minisat22(bootstrap_with=cnf) as solver:
        solver.conf_budget(25000)
        ans = solver.solve_limited()
        if ans is not True:
            return ("UNSAT" if ans is False else "UNKNOWN"), None
        pos = set(v for v in solver.get_model() if v > 0)
    cols = [0]*n
    for i, p in enumerate(pivot):
        cols[p] = 1 << i
    for j in outside:
        cols[j] = sum(1 << i for i in range(r) if A[i, j] in pos)
    return "SAT", cols

def run():
    for n in range(1, 25):
        good = sat_good = covered = 0
        unknown = []
        sample = None
        for raw, b, mult in classes(n):
            if monotonic() >= deadline:
                print("TIME LIMIT", "n", n, "next raw", hex(raw),
                      "verified classes", good, "verified labelled masks", covered,
                      "SAT rescues", sat_good, "UNKNOWN", [hex(x) for x in unknown],
                      flush=True)
                return
            cols = labels(n, b)
            if cols is None:
                status, cols = inverse_sat(n, b)
                if status == "UNSAT":
                    print("PROVED BASIS OBSTRUCTION", n, hex(b), list(bits(b)),
                          "raw", hex(raw), "earlier UNKNOWN at this n", unknown,
                          flush=True)
                    return
                if status == "UNKNOWN":
                    unknown.append(b)
                    print("UNKNOWN", n, hex(b), flush=True)
                    continue
                sat_good += 1
            verify(n, b, cols)
            good += 1
            covered += mult
            if b.bit_count() == n//2 and sample is None and len(set(rotations(n,b))) == n:
                sample = (hex(b), cols.copy())
        if not unknown:
            assert covered == 1 << n
        print("n", n, "verified classes", good, "verified labelled masks", covered,
              "SAT rescues", sat_good, "UNKNOWN", len(unknown),
              "elapsed", round(monotonic()-start, 1),
              "example" if n in (12,18,24) else "",
              sample if n in (12,18,24) else "", flush=True)

run()
```
