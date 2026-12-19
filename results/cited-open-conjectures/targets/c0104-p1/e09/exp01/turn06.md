```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

# Group by the factors (x+h) deleted from A=prod_j (x)_j.
# If q=b*y and f_j is the normalized column polynomial, the proposed identity is
# f_j(b*y)/A_j = product_{h=1}^{j-1} (1 + b*B_{j-h}/(x+h)) 1,
# with smaller h on the left, B_t y^k = (t+k)y^(k+1) - k*y^k.
# Thus every allocation of the same multiset H multiplies exactly
# the same polynomial A / prod_{h in H}(x+h), without rational cancellation.
@cache
def marked(j, H):
    a = {0: 1}
    for h in reversed(H):
        z = defaultdict(int)
        for k, v in a.items():
            z[k+1] += (j-h+k)*v
            if k:
                z[k] -= k*v
        a = z
    return tuple(a.items())

def delta(E):
    return prod(v-u for u, v in combinations(E, 2))

def groups(J):
    r = len(J)
    D = comb(r, 2)

    @cache
    def weight(k, L):
        q = 3-L
        E = tuple(j+t for j, t in zip(J, k))
        a = [comb(D, i) for i in range(q+1)]
        for s, t in combinations(range(r), 2):
            v, w = E[t]-E[s], k[s]-k[t]
            a = [v*p + (w*a[i-1] if i else 0) for i, p in enumerate(a)]
        if L == 1:
            a[q] += delta(tuple(j+2*t for j, t in zip(J, k))) - delta(E)
        return a[q]

    @cache
    def summand(types, L):
        out = 0
        for items in product(*(a for i, a in types)):
            k = [0]*r
            c = 1
            for (i, _), (v, w) in zip(types, items):
                k[i] = v
                c *= w
            out += c*weight(tuple(k), L)
        return out

    positions = [(i, h) for i, j in enumerate(J) for h in range(1, j)]
    G = defaultdict(int)
    for L in range(4):
        for chosen in combinations(positions, L):
            cols = defaultdict(list)
            for i, h in chosen:
                cols[i].append(h)
            H = tuple(sorted(h for i, h in chosen))
            types = tuple((i, marked(J[i], tuple(hs))) for i, hs in cols.items())
            G[H] += summand(types, L)
    return G

def verify(J, G):
    r = len(J)
    n = J[-1]+r-1
    S = sum(J)+comb(r, 2)
    # Bound both polynomial l1 norms at x=1; coefficient packing is injective.
    bd = factorial(r)*(n+1)**S
    bg = prod(factorial(j) for j in J)*sum(abs(c) for c in G.values())
    B = 1 << (max(bd, bg).bit_length()+2)
    A = prod(B+h for j in J for h in range(j))
    recovered = 0
    for H, c in G.items():
        w, rem = divmod(A, prod(B+h for h in H))
        assert not rem
        recovered += c*w

    @cache
    def P(n):
        a = [B if n else 1, 0, 0, 0]
        for h in range(1, n):
            a = [(B+h)*v + ((n-h)*a[k-1] if k else 0) for k, v in enumerate(a)]
        return a

    @cache
    def det(C):
        if not C:
            return (1, 0, 0, 0)
        i = len(C)-1
        a = [0]*4
        for t, j in enumerate(C):
            u, v = P(i+j), det(C[:t]+C[t+1:])
            for k in range(4):
                a[k] += (-1)**(t+i)*sum(u[d]*v[k-d] for d in range(k+1))
        return tuple(a)

    raw = det(J)[3]
    assert raw == recovered, ("deleted-factor formula mismatch", J)
    digits = []
    while raw:
        c = raw % B
        if 2*c > B:
            c -= B
        digits.append(c)
        raw = (raw-c)//B
    return digits

tests = [J for r in range(1, 6) for J in combinations(range(9), r)]
tests += [(3,4,5,6,7,8), (0,1,3,6,7,9), (2,3,5,8,9,10,12),
          (2,4,6,9,10,14,17), (0,1,3,6,7,9,12,13),
          (0,1,2,4,7,8,9,10,12), (1,2,3,4,5,6,7,8,9,10)]
counts, minors, coeffs = Counter(), Counter(), Counter()
first = {}
for J in tests:
    G = groups(J)
    full = verify(J, G)
    minors[len(J)] += 1
    coeffs["positive"] += sum(c > 0 for c in full)
    for k, c in enumerate(full):
        if c < 0:
            print("DIRECT NEGATIVE: I,J,k,a-degree,b-degree,c =",
                  tuple(range(len(J))), J, k, sum(J)+comb(len(J),2)-k-3, 3, c)
            raise SystemExit
    for H, c in G.items():
        counts[len(H), "+" if c > 0 else "-" if c < 0 else "0"] += 1
        if c < 0 and len(H) not in first:
            first[len(H)] = (J, H, c)
    if J in ((1,2,3), (0,3,4)):
        print("J, nonzero deleted-factor scalar weights:", J,
              sorted((H,c) for H,c in G.items() if c))
print("Independent (8.1) checks by rank:", sorted(minors.items()), dict(coeffs))
print("Signs by number of deleted factors:", sorted(counts.items()))
print("First negative scalar group per layer (not a minor):", sorted(first.items()))
```
