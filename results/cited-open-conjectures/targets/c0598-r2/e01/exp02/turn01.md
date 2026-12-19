```python
from itertools import product
from collections import Counter
import sympy as sp

d, t = sp.symbols("d0:6"), sp.symbols("t0:5")
G = sp.diag(*d)
for i in range(5):
    G[i, i+1] = G[i+1, i] = t[i]
print("P6 Gram minor, rows 1..5 and columns 2..6:", G[:5, 1:].det())

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def test(q):
    # For q=9 encode a+b*u as a+3*b, with u^2=-1 over F_3.
    p = 3 if q == 9 else q
    def add(a, b):
        return (a % p + b % p) % p + p*((a//p + b//p) % p)
    def mul(a, b):
        h, a = divmod(a, p)
        k, b = divmod(b, p)
        return (a*b-h*k) % p + p*((a*k+b*h) % p)
    S = [[add(a,b) for b in range(q)] for a in range(q)]
    M = [[mul(a,b) for b in range(q)] for a in range(q)]
    inv = [None] + [M[a].index(1) for a in range(1,q)]
    def B(v,w):
        return S[S[M[v[0]][w[2]]][M[v[1]][w[3]]]][S[M[v[2]][w[0]]][M[v[3]][w[1]]]]
    def ray(v):
        h = inv[next(a for a in v if a)]
        return tuple(M[h][a] for a in v)

    P = [(0,)*i + (1,) + tail for i in range(4)
         for tail in product(range(q), repeat=3-i)]
    iso = [v for v in P if B(v,v) == 0]
    V = P + iso
    first = {v:i for i,v in enumerate(P)}
    n = len(V)
    full = (1 << n) - 1
    bit = [1 << i for i in range(n)]
    A = [sum(bit[j] for j,w in enumerate(V) if i != j and B(v,w))
         for i,v in enumerate(V)]
    C = [a | b for a,b in zip(A,bit)]  # closed neighborhoods

    reached = frontier = 1
    while frontier:
        nxt = 0
        for i in bits(frontier):
            nxt |= A[i]
        frontier = nxt & ~reached
        reached |= frontier

    # After fixing i<j, a third vertex must dominate every uncovered w.
    higher = [full ^ ((1 << (j+1))-1) for j in range(n)]
    dom3 = 0
    for i in range(n):
        for j in range(i+1,n):
            candidates = higher[j]
            for w in bits(full & ~(C[i] | C[j])):
                candidates &= C[w]
                if not candidates:
                    break
            dom3 += candidates.bit_count()

    e1,e2,f1,f2 = [tuple(int(h == j) for h in range(4)) for j in range(4)]
    x,j,k,l = map(first.__getitem__, (e1,e2,f1,f2))
    basis_uncovered = (full & ~(C[x] | C[j] | C[k] | C[l])).bit_count()
    triple_uncovered = (full & ~(C[x] | C[j] | C[l])).bit_count()
    path = [x,k,first[(1,1,0,0)],l,j]
    path_ok = all(bool(A[a] & bit[b]) == (h+1 == s)
                  for h,a in enumerate(path) for s,b in enumerate(path) if h < s)

    # A threatened robber at r needs a legal reply outside the new cop's C[z].
    min_start = min((full ^ c).bit_count() for c in C)
    min_reply = min((C[r] & ~C[z]).bit_count()
                    for r in range(n) for z in bits(A[r]))

    # Test the proposed y,y+r move from a stack on e1, including its twin.
    safe = full ^ C[x]
    traps = 0
    for r in bits(safe):
        common = A[x] & A[r]
        if not common:
            continue
        a = next(bits(common))
        v = tuple(S[h][s] for h,s in zip(V[a],V[r]))
        if any(v):
            b = first[ray(v)]
            if C[x] & bit[b] and not (C[r] & ~(C[a] | C[b])):
                traps += 1

    print(f"q={q} rays={len(P)} isotropic={len(iso)} n={n} connected_size={reached.bit_count()}")
    print(" complement degree:multiplicity", sorted(Counter((full ^ c).bit_count() for c in C).items()))
    print(" dominating triples, uncovered by (e1,e2,f2), uncovered by basis, induced P5 witness:",
          dom3, triple_uncovered, basis_uncovered, path_ok)
    print(" one-cop minimum safe starts and minimum replies when threatened:", min_start, min_reply)
    print(" two-cop traps verified / safe robber starts:", traps, "/", safe.bit_count(), flush=True)

    if q <= 5:
        count = [0]*7
        def extend(last, free, depth):
            choices = A[last] & free
            count[depth+1] += choices.bit_count()
            if depth < 5 and choices:
                onward = free & ~C[last]
                if onward:
                    for z in bits(choices):
                        extend(z, onward, depth+1)
        for i in range(n):
            extend(i, full, 1)
        print(" induced P5, P6 vertex-set counts:", count[5]//2, count[6]//2, flush=True)

for q in (3,5,7,9):
    test(q)
```
