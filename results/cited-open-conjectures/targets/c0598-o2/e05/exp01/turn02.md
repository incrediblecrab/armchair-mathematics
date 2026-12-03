```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import shutil

print("Local graph generators:", {p: shutil.which(p) for p in ("geng", "nauty-geng", "genreg")})

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def extend(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i,a in enumerate(A)) + (m,)

def has_p6(A):
    def dfs(x, free, left):
        opts = free & A[x]
        if left == 1:
            return bool(opts)
        avail = free & ~A[x]
        return any(dfs(y, avail, left-1) for y in bits(opts))
    return any(dfs(x, ((1 << len(A))-1) ^ (1 << x), 5) for x in range(len(A)))

def parts(A, m):
    while m:
        c = m & -m
        f = c
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & m & ~c
            c |= f
        yield c
        m ^= c

def copwin(A, m):
    while m & (m-1):
        for i in bits(m):
            ni = (A[i] | 1 << i) & m
            if any(not (ni & ~(A[j] | 1 << j)) for j in bits(A[i] & m)):
                m ^= 1 << i
                break
        else:
            return False
    return True

# Exact evasion game: cops may use every vertex; robber is confined to mask H.
def fp2(A, H):
    B = [a | 1 << i for i,a in enumerate(A)]
    C = list(combinations_with_replacement(range(len(A)),2))
    idx = {c:i for i,c in enumerate(C)}
    lookup = [[idx[tuple(sorted((i,j)))] for j in range(len(A))] for i in range(len(A))]
    moves = [{lookup[u][v] for u in bits(B[i]) for v in bits(B[j])} for i,j in C]
    S = [H & ~(B[i] | B[j]) for i,j in C]
    while True:
        reach = []
        for m in S:
            u = 0
            for j in bits(m):
                u |= B[j]
            reach.append(u)
        T = []
        for m,ds in zip(S,moves):
            for d in ds:
                m &= reach[d]
                if not m:
                    break
            T.append(m)
        if T == S:
            return sum(m.bit_count() for m in S), sum(bool(m) for m in S), len(C)
        S = T

L = list(combinations(range(5), 2))
P = tuple(sum(1 << j for j,b in enumerate(L) if set(a).isdisjoint(b)) for a in L)
def perms10():
    for s in permutations(range(5)):
        p = [L.index(tuple(sorted((s[i],s[j])))) for i,j in L]
        t = [0]*1024
        for m in range(1,1024):
            b = m & -m
            t[m] = t[m ^ b] | (1 << p[b.bit_length()-1])
        yield t
group = list(perms10())
reps = sorted({min(t[m] for t in group) for m in range(1,1024)})
print("Nonempty one-vertex Petersen extensions up to the marked S5 action:", len(reps))

for extra in (False, True):
    stats = Counter()
    witnesses = []
    percore = []
    for z in (reps if extra else [0]):
        H = extend(P,z) if extra else P
        n = len(H)
        full = (1 << n)-1
        if has_p6(H):
            stats["core contains P6"] += 1
            continue
        if fp2(H,full)[1] == 0:
            stats["core two-cop-win"] += 1
            continue
        stats["P6-free three-or-more-cop cores"] += 1
        stab = [t for t in group if t[z] == z]
        corecounts = Counter()
        for m in range(1, full+1):
            if any(t[m & 1023] < (m & 1023) for t in stab):
                continue
            orbit = len({t[m & 1023] for t in stab})
            A = extend(H,m)
            if has_p6(extend(A,1 << n)):
                continue
            corecounts["compatible"] += orbit
            stats["attachment mask orbits compatible"] += 1
            J = full ^ m
            if all(copwin(H,c) for c in parts(H,J)):
                corecounts["stationary x suffices"] += orbit
                continue
            states, openings, total = fp2(A,full)
            if openings < total:
                corecounts["mobile x suffices"] += orbit
            else:
                corecounts["survive restricted fp2"] += orbit
                witnesses.append((z,m,orbit,states,openings))
        percore.append((z,dict(corecounts)))
    print("extra vertex:", extra, "core statistics:", dict(stats))
    print("counts per core representative (labeled attachment masks):", percore)
    print("unresolved (Petersen-extension mask, x mask, orbit, states, openings):",
          len(witnesses), witnesses[:30], flush=True)
```
