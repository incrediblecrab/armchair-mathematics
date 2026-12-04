```python
from math import gcd
from random import Random
from time import monotonic
from collections import Counter

def bits(x):
    while x:
        z = x & -x
        yield z.bit_length() - 1
        x ^= z

def rot(x, t, m):
    return ((x << t) | (x >> (m-t))) & ((1 << m)-1)

def blocks(A, m):
    return sorted({rot(A, t, m) for t in range(m)})

def independent(cols, A):
    basis = {}
    for j in bits(A):
        x = cols[j]
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if not x:
            return False
        basis[x.bit_length()] = x
    return True

def transpose_permutation(span, x, swaps):
    for j in bits(x):
        k, low = swaps[j]
        span = ((span & low) << k) | ((span >> k) & low)
    return span

def certificate(m, A, attempts):
    q = A.bit_count()
    rng = Random((m << m) + A)
    BB = blocks(A, m)
    at = [[s for s, M in enumerate(BB) if M >> j & 1] for j in range(m)]
    dim = 1 << q
    universe = (1 << dim)-1
    swaps = [(1 << j, universe // ((1 << (1 << j))+1)) for j in range(q)]
    order = list(range(m))
    for trial in range(attempts):
        if trial:
            rng.shuffle(order)
        span = [1]*len(BB)
        counts = [0]*len(BB)
        cols = [0]*m
        for j in order:
            forbidden = 0
            for s in at[j]:
                forbidden |= span[s]
            allowed = universe ^ forbidden
            if not allowed:
                break
            if trial:
                start = rng.randrange(dim)
                upper = (allowed >> start) << start
                if upper:
                    allowed = upper
            x = (allowed & -allowed).bit_length()-1
            cols[j] = x
            for s in at[j]:
                counts[s] += 1
                if counts[s] < q:
                    span[s] |= transpose_permutation(span[s], x, swaps)
        else:
            assert all(independent(cols, M) for M in BB)
            return trial+1, cols
    return None, None

# If columns are independent on every B+t, their row space partitions the
# cube into 2^b-cliques of incompatible states (cosets of that row space).
# If the constructed columns instead represent D, the kernel of their
# matrix projects bijectively onto each B+t, giving the same partition.
# Every selected state then forces the other 2^b-1 states in its clique
# into N. This certifies the exact optimum 0 over ALL intersecting I.
hard = [(14,5463),(14,277),(15,4683),(15,1059),
        (16,21847),(16,4371),(16,4373)]
for m,B in hard:
    D = ((1 << m)-1) ^ B
    A = min((B,D), key=int.bit_count)
    t, c = certificate(m,A,1500)
    print("previously unresolved: m,B,represented-mask,attempt,columns",
          m,B,A,t,c,flush=True)

end = monotonic()+249
for m in range(5,20):
    units = [a for a in range(1,m) if gcd(a,m)==1]
    full = (1 << m)-1
    seen = set()
    cnt = Counter()
    failures = []
    for A in range(1,1 << m):
        if A.bit_count() > m//2 or A in seen:
            continue
        if monotonic() >= end:
            print("partial",m,dict(cnt),"unresolved",failures[:100],flush=True)
            raise SystemExit
        pts = list(bits(A))
        orbit = {rot(sum(1 << (a*j % m) for j in pts),t,m)
                 for a in units for t in range(m)}
        seen.update(orbit)
        multiplicity = len(orbit) * (1 if len(pts)*2 == m else 2)
        cnt["classes on smaller side"] += 1
        cnt["labelled B covered or attempted"] += multiplicity
        t,c = certificate(m,A,40)
        if c is None:
            failures.append(A)
            cnt["unresolved classes"] += 1
            cnt["unresolved labelled B"] += multiplicity
        else:
            cnt["largest successful attempt"] = max(cnt["largest successful attempt"],t)
            cnt["first-attempt certificates"] += (t == 1)
    assert cnt["labelled B covered or attempted"] == (1 << m)-2
    print("complete m",m,dict(cnt),"unresolved smaller masks",failures[:100],flush=True)
```
