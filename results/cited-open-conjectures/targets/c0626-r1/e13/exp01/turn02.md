```python
from itertools import combinations
from math import comb
from pysat.solvers import Solver

# WLOG permute the output coordinates so I maximizes rank(A+P) over
# permutation matrices P. If x(A+I)=1 is soluble, x is balanced.
# Otherwise the right kernel has an odd vector v. As M is even and both
# kernels contain 1, the left kernel also has a nonconstant vector u.
# Swapping i,j increases rank if both u and v distinguish i,j: the
# update is (e_i+e_j)(e_i+e_j)^T, outside both old spaces.
def exchange_obstruction(s, m):
    base = s.nof_vars()
    u = list(range(base + 1, base + m + 1))
    v = list(range(base + m + 1, base + 2*m + 1))
    for z in (u, v):
        s.add_clause(z)
        s.add_clause([-i for i in z])
    for i, j in combinations(range(m), 2):
        for a in (0, 1):
            for b in (0, 1):
                s.add_clause([-z if val else z for z, val in
                              zip((u[i], u[j], v[i], v[j]), (a, 1-a, b, 1-b))])
    # Deliberately omit the kernel equations: UNSAT of this relaxation
    # already excludes every rank-maximal obstruction.

def refine10():
    m = 10
    with Solver(name="g4") as s:
        nv = m*m
        A = [list(range(1+i*m, 1+(i+1)*m)) for i in range(m)]
        def xor(a, b):
            nonlocal nv
            nv += 1
            c = nv
            for clause in ([a,b,-c], [-a,-b,-c], [a,-b,c], [-a,b,c]):
                s.add_clause(clause)
            return c
        for line in A + list(zip(*A)):
            z = line[0]
            for a in line[1:]:
                z = xor(z, a)
            s.add_clause([z])
        cache = {1 << i: A[i] for i in range(m)}
        def out(x):
            if x not in cache:
                b = x & -x
                cache[x] = [xor(a,c) for a,c in zip(out(x ^ b), cache[b])]
            return cache[x]
        by_weight = [[y for y in range(1 << m) if y.bit_count() == w]
                     for w in range(m+1)]
        for step in range(2):
            s.conf_budget(2000)
            status = s.solve_limited()
            if status is not True:
                print("M=10 uncompressed refinement status:", status, flush=True)
                break
            pos = {v for v in s.get_model() if v > 0}
            rows = [sum((a in pos) << j for j,a in enumerate(r)) for r in A]
            images = [0]
            for r in rows:
                images += [v ^ r for v in images]
            bad = [x for x in range(0, 1 << m, 2)
                   if x.bit_count() + images[x].bit_count() == m]
            print("M=10 refinement", step+1, "row masks", rows, "indexed N_M", len(bad),
                  flush=True)
            assert bad
            for x in bad:
                bits = out(x)
                for y in by_weight[m - x.bit_count()]:
                    s.add_clause([-a if (y >> j) & 1 else a for j,a in enumerate(bits)])
        exchange_obstruction(s, m)
        assert s.solve() is False
        print("M=10 incremental XOR/cardinality SAT with exchange cut: UNSAT", flush=True)

def rank(rows):
    piv = {}
    for z in rows:
        while z:
            p = z.bit_length()-1
            if p not in piv:
                piv[p] = z
                break
            z ^= piv[p]
    return len(piv)

def matching_witness(rows):
    m = len(rows)
    full = (1 << m) - 1
    perm = [1 << i for i in range(m)]
    steps = 0
    while True:
        B = [a ^ b for a,b in zip(rows, perm)]
        r = rank(B)
        if r == m-1:
            break
        for i,j in combinations(range(m), 2):
            C = B[:]
            d = perm[i] ^ perm[j]
            C[i] ^= d
            C[j] ^= d
            if rank(C) == r+1:
                perm[i],perm[j] = perm[j],perm[i]
                steps += 1
                break
        else:
            raise AssertionError(("stuck", rows, perm))
    piv = {}
    for i,z in enumerate(B):
        x = 1 << i
        while z:
            p = z.bit_length()-1
            if p not in piv:
                piv[p] = (z,x)
                break
            a,b = piv[p]
            z,x = z^a,x^b
    z,x = full,0
    while z:
        a,b = piv[z.bit_length()-1]
        z,x = z^a,x^b
    if x & 1:
        x ^= full
    y = 0
    for i,a in enumerate(rows):
        if (x >> i) & 1:
            y ^= a
    assert x.bit_count() + y.bit_count() == m
    return steps, x, y

refine10()
for m in (6,10,12,14,18):
    # Independent exhaustive enumeration of pair-signature tables:
    # cells are counts of (u_i,v_i) = 00,01,10,11 respectively.
    good = []
    for a in range(m+1):
        for b in range(m-a+1):
            for c in range(m-a-b+1):
                d = m-a-b-c
                if min(a+b,c+d,a+c,b+d) > 0:
                    good.append(a*d+b*c)
    with Solver(name="g4") as s:
        exchange_obstruction(s,m)
        assert not s.solve()
    full = (1 << m)-1
    rows = [1]*(m-1) + [full^1]  # singular family attaining N_M=1
    w = matching_witness(rows)
    identity_steps, _, _ = matching_witness([1 << i for i in range(m)])
    # Punctured columns are m copies of 1 plus the following m-1 terms.
    # Enumerate indexed subsets of those terms; choose copies via binomial.
    tail = [(1 << (m-1))-2] + [1 << j for j in range(1,m-1)]
    data = [(0,0)]
    for h in tail:
        data += [(j+1,z^h) for j,z in data]
    N = sum(comb(m,m-j) for j,z in data if z == ((m-j) & 1))
    assert min(good) == N == 1
    print("M", m, "nonconstant signature tables", len(good),
          "minimum improving pairs", min(good), "obstruction UNSAT",
          "identity swaps", identity_steps, "singular (swaps,x,xA)", w,
          "direct indexed N_M", N, flush=True)
```
