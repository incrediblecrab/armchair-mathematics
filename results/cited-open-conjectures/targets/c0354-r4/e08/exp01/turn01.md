```python
from math import comb
from collections import Counter
import sympy as sp

def L(d, h):
    return sum(comb(d, i) for i in range(h + 1))

def product(p, q):
    return 2 * max(L(p + 4, 2), (p + 3) * (q + 3), L(q + 4, 2))

# Bit 0 is the first middle coordinate. Check all self-tests, including
# saturated rows, before using the smaller unsaturated search graph.
U = range(32)
pop = int.bit_count
H = [[max(pop(u & ((1 << j) - 1)) + pop(v & ((1 << j) - 1)) - j
          for j in range(6)) for v in U] for u in U]
Z = [[5 - pop(u) - pop(v) + H[u][v] for v in U] for u in U]

def compatible(r, t):
    u, a, b = r
    v, f, g = t
    return a + f <= H[u][v] and b + g <= Z[u][v]

def rc(u):
    return int(f"{31 ^ u:05b}"[::-1], 2)

allrows = [(u, a, b) for u in U for a in range(6) for b in range(6)
           if compatible((u, a, b), (u, a, b))]
assert max(a + b for u, a, b in allrows) == 2
sat = [r for r in allrows if sum(r[1:]) == 2]
for u, a, b in sat:
    assert pop(u) in (2*a, 2*a + 1) and u == (1 << pop(u)) - 1
    if pop(u) == 2*a + 1:
        u, a, b = rc(u), b, a
    assert u == (1 << (2*a)) - 1
    for v, f, g in allrows:
        if compatible((u, a, b), (v, f, g)):
            assert f + 2*a - pop(v & u) <= a
            assert g + pop(v & (31 ^ u)) <= b + 1
print("Saturated rows (trace mask, A, B):", sat)

# Exact piecewise-polynomial certificates for the saturated layer bound.
# No p >= q restriction here: reversal may exchange p and q.
d, e, x, y = sp.symbols("d e x y")
def C(z, i):
    return sp.prod(z-j for j in range(i)) / sp.factorial(i)
def LS(z, h):
    return sum(C(z, i) for i in range(h+1))

branches = [
    # A, indices i for which i/d is used, dominating product, substitution
    (0, (), "q-end", {}),
    (1, (), "middle", {}),
    (1, (1,), "q-end", {d: 3+x, e: 2*(3+x)+y}),
    (2, (), "p-end", {}),
    (2, (2,), "middle", {d: 5+x, e: (5+x+y)/2}),
    (2, (1,2), "middle", {d: 5+x, e: 5+x+y}),
]
for a, use_i, tag, sub in branches:
    b = 2-a
    k = b+1
    p, q = d-2*a, e-2*b-1
    S = LS(d,a)*LS(e,k-1) + C(e,k)*sum(
        C(d,i)*(i/d if i in use_i else k/e) for i in range(a+1))
    T = {"q-end": 2*LS(q+4,2), "middle": 2*(p+3)*(q+3),
         "p-end": 2*LS(p+4,2)}[tag]
    gap = sp.cancel(T-S).subs(sub, simultaneous=True).expand()
    assert all(v >= 0 for v in sp.Poly(gap,x,y).coeffs())
    print("Saturated (A, hole-dominant layers, product, gap):", a, use_i, tag, gap)

# Exact weighted clique search. Enumerate only positive-budget row choices:
# all zero-budget rows are mutually compatible, so their optimal completion
# is unique. eligible includes the traces of the chosen positive-budget
# rows themselves; those traces contribute 1 to c, not a second row.
R = [(u,a,b) for a,b in ((1,0),(0,1)) for u in U if
     compatible((u,a,b),(u,a,b))]
m = len(R)
ALL = (1 << 32)-1
later = [sum(1 << j for j in range(i+1,m) if r[0] != R[j][0]
             and compatible(r,R[j])) for i,r in enumerate(R)]
zero_ok = [sum(1 << v for v in U if compatible(r,(v,0,0))) for r in R]
assert all(compatible((u,0,0),(v,0,0)) for u in U for v in U)

# D[a,b] is the largest possible occupied-trace count at these budgets.
D, witness, by_depth = {}, {}, Counter()
def visit(cand, eligible, a, b, chosen):
    by_depth[a+b] += 1
    key, c = (a,b), pop(eligible)
    if c > D.get(key,-1):
        D[key], witness[key] = c, (chosen, eligible)
    while cand:
        bit = cand & -cand
        cand ^= bit
        i = bit.bit_length()-1
        visit(cand & later[i], eligible & zero_ok[i],
              a+R[i][1], b+R[i][2], chosen | bit)
visit((1 << m)-1, ALL, 0, 0, 0)
print("Bonus vertices, compatible forward edges:", m, sum(map(pop,later)))
print("Bonus cliques by depth:", sorted(by_depth.items()))
print("D[a,b] transcript; rows a, columns b, -1 means impossible:")
for a in range(1+max(a for a,b in D)):
    print(a, [D.get((a,b),-1) for b in range(1+max(b for a,b in D))])
assert all(D.get((b,a)) == c for (a,b),c in D.items())
print("Max a, b, a+b, c+a+b:",
      max(a for a,b in D), max(b for a,b in D), max(a+b for a,b in D),
      max(c+a+b for (a,b),c in D.items()))

def certify_candidate(p,q,key):
    chosen, eligible = witness[key]
    rows = {R[i][0]: R[i][1:] for i in range(m) if chosen >> i & 1}
    rows.update({v:(0,0) for v in U if eligible >> v & 1 and v not in rows})
    F = [h | (u << p) | (t << (p+5))
         for u,(a,b) in rows.items()
         for h in range(1 << p) if p-pop(h) <= a
         for t in range(1 << q) if pop(t) <= b]
    n = p+q+5
    I = min(pop(f & g) for f in F for g in F)
    J = min(n-pop(f | g) for f in F for g in F)
    assert I >= p and J >= q and len(set(F)) == len(F) > product(p,q)
    print("COUNTEREXAMPLE n,p,q; rows; pair minima; cardinality, benchmark:",
          (n,p,q),sorted(rows.items()),(I,J),len(F),product(p,q))

print("Finite search: for each p, (unsaturated optimum, M-optimum) in q=1..p order")
for p in range(1,10):
    line = []
    for q in range(1,p+1):
        best,key = max((c+a*p+b*q,(a,b)) for (a,b),c in D.items())
        M = product(p,q)
        line.append((best,M-best))
        if best > M:
            certify_candidate(p,q,key)
    print(p, line)
```
