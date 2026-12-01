```python
from itertools import product
from math import comb, prod
from collections import Counter
import sympy as sp

N = [sum(1 << (j-1) for j in a) for a in
     [(1,2,3), (3,4,5), (5,6,7,1), (1,3,5)]]
cap = tuple(n.bit_count() for n in N)
coords = list(product(*(range(c+1) for c in cap)))
hall = []
for I in range(16):
    union = 0
    for i in range(4):
        if I >> i & 1:
            union |= N[i]
    hall.append((union.bit_count(), [i for i in range(4) if not (I >> i & 1)]))
slots = [(T.bit_count(), [i for i in range(4) if N[i] & ~T]) for T in range(128)]
def rank(s, terms):
    return min(d + sum(s[i] for i in ix) for d, ix in terms)
R = {s: rank(s, hall) for s in coords}
assert all(R[s] == rank(s, slots) for s in coords)

# A capped coordinate denotes the whole block. Any matching uses at most cap[i]
# elements of block i, so a proper partial coordinate >= cap[i] cannot be flat.
F = sorted((s for s in coords if all(
    s[i] == cap[i] or R[s[:i] + (s[i]+1,) + s[i+1:]] > R[s]
    for i in range(4))), key=lambda s: R[s])
r = [R[s] for s in F]
assert F[0] == (0,0,0,0) and F[-1] == cap and r[-1] == 7
edges = []
for i,s in enumerate(F):
    row = []
    for j in range(i+1, len(F)):
        u = F[j]
        if all(a <= b for a,b in zip(s,u)):
            factors = [(k,s[k],u[k]-s[k]) for k in range(4) if s[k] < u[k] < cap[k]]
            row.append((j, r[j]-r[i], factors))
    edges.append(row)
print("Flat types by rank:", [r.count(k) for k in range(8)],
      "strict comparable type pairs:", sum(map(len,edges)))

def compute(m, flag_check=False):
    U = [None]*len(F)
    flags = [{} for _ in F] if flag_check else None
    for i in reversed(range(len(F))):
        k = 7-r[i]
        p = [0]*k + [1]
        if flag_check:
            flags[i][0] = 1
        for j,d,factors in edges[i]:
            w = prod(comb(m[b]-a, h) for b,a,h in factors)
            for e,c in enumerate(U[j]):
                wc = w*c
                for l in range(e,e+d+1):
                    p[l] -= wc
            if flag_check and r[j] < 7:
                bit = 1 << (r[j]-1)
                for mask,c in flags[j].items():
                    dest = mask | bit
                    flags[i][dest] = flags[i].get(dest,0) + w*c
        if k:
            assert p.pop() == 0
        U[i] = p
    H = tuple(-c for c in U[0])
    rem = list(H)
    G = []
    for j in range(4):
        c = rem[j]
        G.append(c)
        for h in range(7-2*j):
            rem[h+j] -= c*comb(6-2*j,h)
    assert not any(rem)
    if flag_check:
        beta = [flags[0].get(mask,0) for mask in range(64)]
        for bit in (1,2,4,8,16,32):
            for mask in range(64):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        check = [0]*4
        for S in range(32):
            if not (S & (S << 1)):
                check[S.bit_count()] += beta[63 ^ S]
        assert check == G
    return tuple(G), H

q,t = sp.symbols("q t")  # q = m4 - 3
def poly(expr):
    return sp.Poly(expr, q, domain=sp.QQ)
def disc(A,B,C,D):
    return B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D

stats = Counter()
mins = {}
hits = []
for triple in product((4,16,256), repeat=3):
    vals = [compute(triple+(v,), flag_check=(v==3))[0] for v in (3,4,5)]
    g = [poly(a + (b-a)*q + (c-2*b+a)*q*(q-1)/2) for a,b,c in zip(*vals)]
    assert tuple(p.eval(8) for p in g) == compute(triple+(11,))[0]
    delta = disc(*g)
    assert delta.degree() <= 8
    stats["slices"] += 1
    stats["discriminant degree "+str(delta.degree())] += 1
    stats["all shifted gamma coefficients strictly positive"] += int(
        all(p.nth(j)>0 for p in g for j in range(3)))
    stats["all nine shifted discriminant coefficients strictly positive"] += int(
        all(delta.nth(j)>0 for j in range(9)))
    for j in range(9):
        mins[j] = min(mins.get(j,(delta.nth(j),triple)), (delta.nth(j),triple))
    test = {0}
    for name,p in (("discriminant",delta),("cubic leading coefficient",g[3])):
        if p.is_zero:
            print("IDENTICALLY ZERO:", triple,name)
            stats["unresolved identically zero "+name] += 1
            continue
        roots = p.intervals(inf=0, eps=sp.Rational(1,8))
        stats[name+" roots on q>=0, with multiplicity"] += sum(mult for _,mult in roots)
        if roots:
            print("Isolators:",triple,name,roots)
        for (a,b),mult in roots:
            for n in range(int(sp.floor(a))-1,int(sp.ceiling(b))+2):
                if n >= 0:
                    test.add(n)
    # Every integer root and at least one integer from each root-free
    # component containing integers are covered by the isolator neighbors.
    for n in sorted(test):
        coeff = tuple(p.eval(n) for p in g)
        P = sp.Poly(sum(c*t**j for j,c in enumerate(coeff)),t)
        real_nonpos = sum(mult*int(h.count_roots(-sp.oo,0))
                          for h,mult in P.sqf_list()[1])
        if real_nonpos != P.degree():
            m = triple+(n+3,)
            direct,H = compute(m,flag_check=True)
            assert direct == coeff
            hits.append((m,H,direct,disc(*direct),real_nonpos))
    if triple == (4,4,4):
        print("Example m=(4,4,4,3), (Gamma,H*), constant first:",
              compute(triple+(3,)))
        print("Example slice Gamma coefficients as polynomials in q:",
              [p.as_expr() for p in g])
        print("Example discriminant at q=0:",delta.eval(0))
print("Summary:",dict(stats))
print("Minimum shifted discriminant coefficient and attaining triple, by degree:",
      [mins[j] for j in range(9)])
print("Counterexamples (m,H*,Gamma,discriminant,nonpositive Gamma root count):",hits)
```
