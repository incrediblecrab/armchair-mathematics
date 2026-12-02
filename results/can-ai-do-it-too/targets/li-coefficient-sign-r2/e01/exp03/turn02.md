```python
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import Counter

def node(*children):
    return (1 + sum(t[0] for t in children), children)

def extend(t, length):
    for _ in range(length):
        t = node(t)
    return t

def path(length):
    return extend(node(), length - 1)

def tree(t, quotient):
    a,b,c,e,d = t
    if b < e:
        a,b,c,e = c,e,a,b
    k = 1 if quotient else 2
    leaves = () if quotient else (node(),)
    far = node(path(k*c), path(k*e), *leaves)
    near = node(extend(far, k*d), path(k*a), *leaves)
    return extend(near, k*b)

# Each part size occupies a six-bit multiplicity field; no carry is possible.
u = [0] + [1 << (6*(i-1)) for i in range(1,33)]

def compute(t):
    # A[i] records closed components when the root component has size i.
    A = [(), {0}]
    for child in t[1]:
        B, finished = dp(child)
        if len(A) == 2:
            A = [(), finished] + B[1:]
        else:
            C = [set() for _ in range(len(A)+len(B)-1)]
            for i in range(1,len(A)):
                for x in A[i]:
                    C[i].update(x+y for y in finished)  # cut
                    for j in range(1,len(B)):
                        C[i+j].update(x+y for y in B[j])  # join
            A = C
    return A, {x+u[i] for i in range(1,len(A)) for x in A[i]}

cached = lru_cache(512)(compute)
def dp(t):
    return cached(t) if t[0] <= 16 else compute(t)

def parts(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n,cap),0,-1):
        for p in parts(n-i,i):
            yield (i,)+p

def enc(p):
    return sum(u[i] for i in p)

for n in range(22,33,2):
    m = n//2
    U = {enc(p):p for p in parts(n,n)}
    Q = {enc(p):enc(2*i for i in p) for p in parts(m,m)}
    pairs = [(a,b) for a in range(1,m) for b in range(a,m) if a+b <= m-4]
    hits, failures = [], []
    total = survivors = 0
    best = None
    for (a,b),(c,e) in combinations_with_replacement(pairs,2):
        d = m-2-a-b-c-e
        if d < 0:
            continue
        t = (a,b,c,e,d)
        total += 1
        q = tree(t,True)
        assert q[0] == m
        qs = dp(q)[1]
        assert qs <= Q.keys()
        if len(qs) < len(Q):
            failures.append({Q[x] for x in Q.keys()-qs})
            continue
        survivors += 1
        T = tree(t,False)
        assert T[0] == n
        support = dp(T)[1]
        assert support <= U.keys() and set(Q.values()) <= support
        missing = U.keys()-support
        if not missing:
            hits.append(t)
        else:
            failures.append(missing)
        if best is None or len(support) > best[0]:
            sample = min((U[x] for x in missing), key=lambda p:(len(p),p), default=None)
            best = (len(support),t,sample)
    print("n,total,quotient_pass,full_pass,p(n):",n,total,survivors,len(hits),len(U))
    print("best quotient survivor (support,parameters,missing example):",best)
    print("CPET parameters (a,b,c,e,d):",hits)
    cover = []
    while failures:
        freq = Counter(x for s in failures for x in s)
        x = min(freq,key=lambda x:(-freq[x],len(U[x]),U[x]))
        cover.append((U[x],freq[x]))
        failures = [s for s in failures if x not in s]
    assert sum(count for _,count in cover)+len(hits) == total
    print("missing upstairs types and newly excluded counts:",cover,flush=True)
```
