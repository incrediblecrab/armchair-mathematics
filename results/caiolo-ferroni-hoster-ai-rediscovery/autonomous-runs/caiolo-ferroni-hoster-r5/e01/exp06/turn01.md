```python
from itertools import product
from math import comb, prod
from collections import Counter
import sympy as sp

p = [0 if s == 0 else 4 if s.bit_count() == 1 else
     6 if s.bit_count() == 2 and s != 0b1100 else 8 for s in range(16)]
assert all(p[s] + p[t] >= p[s & t] + p[s | t] for s,t in product(range(16), repeat=2))
assert all(p[s] <= p[s | t] for s,t in product(range(16), repeat=2))

def rank(a):
    return min(p[s] + sum(a[i] for i in range(4) if not (s >> i) & 1)
               for s in range(16))

# A 4 in a profile denotes a FULL block. Capping an actual size at 4
# preserves rank: adjoining i to a minimizing set costs at most p({i})=4.
profiles = []
for a in product(range(5), repeat=4):
    r = rank(a)
    if all(a[i] == 4 or rank(a[:i] + (a[i]+1,) + a[i+1:]) > r for i in range(4)):
        profiles.append((r,a))
profiles.sort()
print("flat profiles by rank:", sorted(Counter(r for r,a in profiles).items()))
assert profiles[0] == (0,(0,0,0,0)) and profiles[-1] == (8,(4,4,4,4))

edges = []
for j,(s,b) in enumerate(profiles):
    row = []
    for i,(r,a) in enumerate(profiles[:j]):
        if not (r < s and all(x <= y for x,y in zip(a,b))):
            continue
        fixed = prod(comb(y,x) for x,y in zip(a,b) if y < 4)
        picks = tuple((k//2,x) for k,(x,y) in enumerate(zip(a,b)) if y == 4 and 0 < x < 4)
        row.append((i,r,fixed,picks))
    edges.append(row)

stable = [S for S in range(64) if not (S & (S << 1))]
def gamma(m,n,check=False):
    sizes = (m,n)
    flags = []
    aug = []
    for j,(s,b) in enumerate(profiles):
        f = [1] + [0]*((1 << max(0,s-1))-1)
        F = int(s == 0)
        Hstrict = 0
        for i,r,fixed,picks in edges[j]:
            mult = fixed * prod(comb(sizes[k],x) for k,x in picks)
            if r:
                bit = 1 << (r-1)
                for T,v in enumerate(flags[i]):
                    f[bit+T] += mult*v
            if check:
                d = s-r
                # Independent check at x=2 using Props. 4.6 and 4.7.
                signed = (-1)**d * mult * aug[i]
                F -= signed*((1 << (d+1))-1)
                Hstrict += signed*(1 << d)
        flags.append(f)
        aug.append(F)
    h = flags[-1][:]
    for bit in (1,2,4,8,16,32,64):
        for T in range(128):
            if T & bit:
                h[T] -= h[T ^ bit]
    G = tuple(sum(h[127 ^ S] for S in stable if S.bit_count() == k) for k in range(4))
    if check:
        assert F + Hstrict == sum(g*2**k*3**(7-2*k) for k,g in enumerate(G))
    return G

def disc(g):
    a,b,c,d = g  # ascending order
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Along any flag, each block has at most one FULL -> partial transition.
# Its only size-dependent factor is therefore binom(size,k), k<=3.
# Two blocks of each size give separate degree bounds 6 in m and 6 in n.
grid = [[gamma(4+i,4+j,check=(i,j)==(0,0)) for j in range(7)] for i in range(7)]
def differences(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return out

u,v = sp.symbols("u v")  # m-4, n-4
def basis(x,k):
    return prod(x-i for i in range(k))/sp.factorial(k)
B = [[sp.Poly(basis(u,i)*basis(v,j),u,v,domain=sp.QQ) for j in range(7)] for i in range(7)]
Gpol = []
for k in range(4):
    rows = [differences([g[k] for g in row]) for row in grid]
    co = [differences([row[j] for row in rows]) for j in range(7)]
    Gpol.append(sum(B[i][j]*co[j][i] for j,i in product(range(7),repeat=2)))
    print("gamma",k,"at m=4 in basis binom(n-4,j):",rows[0])
for m,n in [(4,4),(4,40),(40,4),(17,19),(100,100)]:
    g = gamma(m,n,check=True)
    assert g == tuple(f.eval({u:m-4,v:n-4}) for f in Gpol)
    print("sample m,n,G,discriminant:",m,n,g,disc(g))

D = disc(Gpol)
def stats(f):
    den,P = f.clear_denoms(convert=True)
    coeff = P.coeffs()
    return dict(degrees=f.degree_list(), terms=len(coeff), negative=sum(int(c<0) for c in map(int,coeff)),
                denominator=den, minimum_scaled=min(coeff), constant_scaled=P.TC())
print("shifted gamma coefficient statistics:",[stats(f) for f in Gpol])
print("shifted discriminant coefficient statistics:",stats(D))
for m in (4,5,8,16,64,256):
    q = D.eval(u,m-4)
    coeff = q.all_coeffs()
    print("slice",m,"degree",q.degree(),"sign variations",
          sp.polys.polytools.degree(q) if False else
          sum(a*b < 0 for a,b in zip([int(sp.sign(c)) for c in coeff if c],
                                     [int(sp.sign(c)) for c in coeff if c][1:])),
          "D(m,4)",q.eval(0))
    if any(c < 0 for c in coeff):
        print("isolating intervals in n-4 >= 0:",q.intervals(inf=0,eps=sp.Rational(1,64)))
if any(c < 0 for c in D.coeffs()):
    print("negative coefficient exponents:",[ij for ij,c in D.terms() if c<0])
    for m in range(4,101):
        for n in range(4,101):
            g = tuple(f.eval({u:m-4,v:n-4}) for f in Gpol) if False else None
            if n == 4:
                qm = D.eval(u,m-4)
            if qm.eval(n-4) < 0:
                g = gamma(m,n,check=True)
                print("COUNTEREXAMPLE:",m,n,g,disc(g))
                raise SystemExit
```
