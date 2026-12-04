```python
from math import comb
from hashlib import sha256
from collections import Counter
import sympy as S

p, q, x, y = S.symbols("p q x y")
def C(n, j):
    return S.prod(n-i for i in range(j)) / S.factorial(j)
def L(n, h):
    return sum(C(n, j) for j in range(h+1))
def positive(expr, *vs):
    poly = S.Poly(S.expand(expr), *vs)
    assert all(c >= 0 for c in poly.coeffs()) and poly.TC() > 0, poly
    return poly.as_expr()

# x=p-1 and y=a*(q-1)-k*p. No ordering of p,q is assumed.
for a in (1, 2, 3):
    k = 4-a
    d, e = p+2*a, q+2*k-1
    f, g = L(d-2,a-1), L(e-1,k-1)
    u, v = C(d-2,a-1), C(e-1,k-1)
    delta = (q-1)/k-p/a
    P, P1 = 2*L(d,a)*g, 2*f*L(e+1,k)
    assert S.expand(P1-P-2*f*v*(delta+p/a)+2*(p-1)*g*u/a) == 0
    diff = (p*f*v-(p-1)*g*u).subs(q, 1+(k*p+y)/a).subs(p, 1+x)
    print("saturated", (a,k), "pfv-(p-1)gu =", positive(diff,x,y), flush=True)

E, G = L(p+6,3), L(p+4,2)
print("mixed split dominance / (p-q):",
      S.factor(((q+3)*G-(p+3)*G.subs(p,q))/(p-q)), flush=True)
t = S.symbols("t")
for r in range(3):
    et, gt = (z.subs(p,3*t+r) for z in (E,G))
    for gap in (et-gt*(t+3), gt*(t+4)-et):
        positive(gap.subs(t,x+6),x)
    cert = []
    for T in (et,et,gt*(t+4),gt*(3*t+r+3)):
        deriv = 6*(t*S.diff(T,t)-2*T)
        cert.append(positive(deriv.subs(t,x+6),x).subs(x,0))
    print("tail residue", r, "derivative certificate constant terms", cert, flush=True)

N = 128
pref = [[(u & ((1<<j)-1)).bit_count() for j in range(8)] for u in range(N)]
H = [[max(aa+bb-j for j,(aa,bb) in enumerate(zip(P,Q)))
      for Q in pref] for P in pref]
rc = [int(f"{127-u:07b}"[::-1],2) for u in range(N)]
assert all(H[rc[u]][rc[v]] == 7-u.bit_count()-v.bit_count()+H[u][v]
           for u in range(N) for v in range(N))
sat = []
for u in range(N):
    for a in range(4):
        b = 3-a
        if 2*a <= H[u][u] and 2*b <= H[rc[u]][rc[u]]:
            sat.append((u,a,b))
            w, i = (u,a) if u.bit_count()==2*a else (rc[u],b)
            assert w==(1<<(2*i))-1
            assert all(H[w][v]==pref[v][2*i] for v in range(N))
print("saturated (trace with low bit first,a,b)",sat,flush=True)

V = [(u,a) for u in range(N) for a in range(3) if 2*a <= H[u][u]]
m = len(V)
bad = [sum(1<<j for j,(v,b) in enumerate(V) if a+b>H[u][v]) for u,a in V]
groups = {}
for i,row in enumerate(bad):
    groups.setdefault(row,[]).append(i)
parts = list(groups.values())
M = len(parts)
full = (1<<M)-1
adj = []
for i,grp in enumerate(parts):
    row = bad[grp[0]]
    adj.append(sum(1<<j for j,others in enumerate(parts)
                   if j!=i and not ((row>>others[0])&1)))
print("cap graph: vertices, edges, conflict-twin classes",
      m, (m*(m-1)-sum(b.bit_count() for b in bad))//2, M, flush=True)

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def cliques(R,P,X):
    if not P:
        if not X:
            yield R
        return
    pivot = max(bits(P|X), key=lambda i:(adj[i]&P).bit_count())
    for i in bits(P & ~adj[pivot]):
        b = 1<<i
        yield from cliques(R|b, P&adj[i], X&adj[i])
        P ^= b
        X |= b

records = []
sizes = Counter()
for R in cliques(0,full,0):
    caps = [-1]*N
    for i in bits(R):
        for j in parts[i]:
            u,a = V[j]
            caps[u] = max(caps[u],a)
    masks = tuple(sum(1<<u for u,c in enumerate(caps) if c==a) for a in range(3))
    records.append(b"".join(z.to_bytes(16,"little") for z in masks))
    sizes[sum(z.bit_count() for z in masks)] += 1
assert len(set(records))==len(records)
print("maximal cap cliques",len(records),"ordered pairs",len(records)**2,
      "sha256(sorted 48-byte records)",sha256(b"".join(sorted(records))).hexdigest())
print("occupied-trace count histogram",sorted(sizes.items()))
```
