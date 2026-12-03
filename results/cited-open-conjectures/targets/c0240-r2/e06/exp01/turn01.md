```python
from itertools import combinations
from collections import defaultdict, Counter
from functools import reduce
from itertools import chain
import random

n = 31
U = (1 << n) - 1
hard = U ^ 1876361083
rng = random.Random(310602)

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a

def rot(x, t):
    return ((x << t) & U) | (x >> (31 - t))

def mul(a, b):
    return reduce(int.__xor__, (a << i for i in bits(b)), 0)

def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

factors = [3] + [g for g in range(33, 64, 2) if rem(U + 2, g) == 0]
assert len(factors) == 7 and reduce(mul, factors, 1) == U + 2
gens = defaultdict(list)
for h in range(128):
    g = reduce(mul, (factors[i] for i in bits(h)), 1)
    gens[32 - g.bit_length()].append(g)
for gs in gens.values():
    gs.sort()

def kernel(g, k, B, s):
    piv = {}
    ker = []
    for i in range(k):
        x = g << i
        while (v := (x & B).bit_length()) in piv:
            x ^= piv[v]
        if v:
            piv[v] = x
        else:
            ker.append(x)
            if len(ker) > s:
                return None
    assert len(ker) == s
    return ker

def graph(D, s):
    V = sorted(D)
    if s == 1:
        return not any(x ^ y in D for x, y in combinations(V, 2))
    # Forward adjacency: a K4 is i < j < k < l with all six edges.
    F = [sum(1 << j for j in range(i + 1, len(V)) if (x ^ V[j]) in D)
         for i, x in enumerate(V)]
    for fi in F:
        for j in bits(fi):
            common = fi & F[j]
            if any(F[k] & common for k in bits(common)):
                return False
    return True

def cyclic(B, s):
    b = B.bit_count()
    for g in gens.get(b + s, ()):
        K = kernel(g, b + s, B, s)
        if K is None:
            continue
        if not s:
            return g, 0
        K = K if s == 1 else [*K, K[0] ^ K[1]]
        D = {rot(x, t) for x in K for t in range(n)}
        if graph(D, s):
            return g, len(D)
    return None

inv = [0] + [pow(i, -1, n) for i in range(1, n)]
def canonical(B):
    P = list(bits(B))
    return min(sum(1 << (((x-a)*inv[(d-a) % n]) % n) for x in P)
               for a in P for d in P if a != d)

print("Cyclic generator convention: bit i is [x^i]g, row i is g << i.")
print("Counts are first success: old cyclic b-basis / s=1 / s=2 / neither.")
for b in range(4, 22):
    if b <= 5:
        cases = sorted({canonical(3 | sum(1 << i for i in A))
                        for A in combinations(range(2, n), b-2)})
        scope = "all affine classes"
    elif b == hard.bit_count():
        cases, scope = [hard], "named mask from log"
    elif not (gens.get(b+1) or gens.get(b+2)):
        continue
    else:
        sample = set()
        while len(sample) < 192:
            sample.add(canonical(sum(1 << i for i in rng.sample(range(n), b))))
        cases, scope = sorted(sample), "sampled affine classes"
    counts = [0]*4
    examples = {}
    for B in cases:
        for s in (0, 1, 2):
            cert = cyclic(B, s)
            if cert is not None:
                counts[s] += 1
                if s:
                    examples.setdefault(s, (B, *cert))
                break
        else:
            counts[3] += 1
    print(b, scope, counts, "examples s:(Bmask,g,|D|)", examples, flush=True)

# Noncyclic s=1 on the one explicitly identified difficult B. Guide the
# search by a sum-free set, then verify the actual kernel union independently.
B = hard
P = list(bits(B))
b = len(P)
k = b + 1
q = 1 << k
windows = [tuple((i+t) % n for i in P) for t in range(n)]
incident = [[t for t, W in enumerate(windows) if j in W] for j in range(n)]
Z = [sum(1 << u for u in range(q) if (u & v).bit_count() % 2 == 0)
     for v in range(q)]
all_u = (1 << q) - 1

def meet(cols, W):
    A = all_u
    for j in W:
        A &= Z[cols[j]]
    return A

def noncyclic():
    rr = random.Random(317636)
    for mode in ("nonlinear", "hyperplane"):
        # The five low-bit labels form a sum-free set with an odd dependency.
        cap = {u for u in range(1, q) if
               ((u & 15) in (1, 2, 4, 8, 15) if mode == "nonlinear" else u & 1)}
        assert graph(cap, 1)
        forbidden = all_u ^ (1 | sum(1 << u for u in cap))
        for restart in range(30):
            cols = [rr.randrange(1, q) for _ in range(n)]
            for step in range(450):
                K = [meet(cols, W) for W in windows]
                bad = [i for i, A in enumerate(K) if A & forbidden]
                if not bad:
                    if meet(cols, range(n)) != 1:
                        break
                    D = set(chain.from_iterable(bits(A ^ 1) for A in K))
                    assert all(A.bit_count() == 2 for A in K) and graph(D, 1)
                    linear = any(all((v & u).bit_count() % 2 for u in D)
                                 for v in range(1, q))
                    return (mode, restart, step, cols, len(D), linear,
                            [A.bit_length()-1 for A in K])
                j = rr.choice(windows[rr.choice(bad)])
                partial = [forbidden & meet(cols, (i for i in windows[t] if i != j))
                           for t in incident[j]]
                if rr.randrange(12) == 0:
                    cols[j] = rr.randrange(1, q)
                else:
                    scores = [sum((A & Zv).bit_count() for A in partial) for Zv in Z]
                    best = min(scores[1:])
                    cols[j] = rr.choice([v for v in range(1, q) if scores[v] == best])
    return None

print("Noncyclic target B =", P, "star size =", 1 << (n-b))
print("s=1 result (mode,restart,step,columns,|D|,has_basis_subcode,kernel_by_shift):",
      noncyclic(), flush=True)
```
