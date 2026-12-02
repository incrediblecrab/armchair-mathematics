```python
from functools import cache
from sympy import ZZ, Poly, symbols, sign
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
q, m = u + 2, v + 3

@cache
def gaussian(i, a):
    if a == 0 or a == i:
        return R.one
    return gaussian(i-1, a-1) + q**a * gaussian(i-1, a)

@cache
def flags(i, j, mask):
    if not mask:
        return R.one
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum((gaussian(i, k-b) * (m if (j,b) == (2,1) else 1)
                * flags(k-b, b, rest)
                for b in range(j+1) if 0 <= k-b <= i), R.zero)

beta = [flags(7, 2, mask) for mask in range(256)]
for bit in (1 << i for i in range(8)):
    for mask in range(256):
        if mask & bit:
            beta[mask] = beta[mask] - beta[mask ^ bit]

g = [R.zero for _ in range(5)]
for s in range(128):
    if not (s & (s << 1)):
        g[s.bit_count()] += beta[255 ^ s]
assert g[0] == q**21 * (m-1)
assert all(max(j for i,j in p) == 1 for p in g)

t = symbols("t")
def at(p, Q, M):
    return sum(int(c)*(Q-2)**i*(M-3)**j for (i,j),c in p.items())

def variations(seq):
    s = [int(sign(z)) for z in seq if z != 0]
    return sum(a != b for a,b in zip(s,s[1:]))

def sample(Q, M):
    coeff = [at(p,Q,M) for p in g]
    G = Poly.from_list(coeff[::-1], t, domain=ZZ)
    S = G.exquo(G.gcd(G.diff()))
    st = S.sturm()
    print("q,m =", (Q,M), "G ascending =", coeff, "deg S =", S.degree(),
          "V(-inf),V(0) =", (variations([(-1)**p.degree()*p.LC() for p in st]),
                              variations([p.eval(0) for p in st])), flush=True)

sample(2,3)

# Principal subresultants of (G,G'), computed over Z[u,v].
# At index j, retain the first 7-2j columns of the shifted Sylvester rows.
f = g[::-1]
df = [(4-k)*f[k] for k in range(4)]
def psc(j):
    n = 7-2*j
    rows = []
    for coeff, count in ((f,3-j), (df,4-j)):
        for shift in range(count):
            rows.append(([R.zero]*shift + coeff + [R.zero]*n)[:n])
    dp = {0:R.one}
    for row in rows:
        nxt = {}
        for used, old in dp.items():
            for col, entry in enumerate(row):
                bit = 1 << col
                if used & bit or not entry:
                    continue
                term = old * entry
                if (used >> (col+1)).bit_count() % 2:
                    term = -term
                new = used | bit
                nxt[new] = nxt.get(new, R.zero) + term
        dp = nxt
    return dp[(1<<n)-1]

for j, orientation in ((3,1),(2,-1),(1,-1),(0,1)):
    p = orientation * psc(j)
    neg = [(ij,int(c)) for ij,c in p.items() if c < 0]
    print("signed PSC index", j,
          "bidegree", (max(i for i,k in p), max(k for i,k in p)),
          "nonzero", len(p), "negative", len(neg),
          "constant", p.get((0,0),0), "first negatives", sorted(neg)[:2],
          flush=True)
```
