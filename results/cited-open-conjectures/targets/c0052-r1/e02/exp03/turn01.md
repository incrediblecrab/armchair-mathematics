```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb, gcd

# A homogeneous monomial x^a y^b z^c is keyed by 64*a+b;
# its total degree determines c. No exponent here exceeds 28.
K = 64

@cache
def monomial_block(a, b, c, r):
    """[u^r] X^a Y^b Z^c, with X=x+uYZ, Y=y+uXZ, Z=z+uXY."""
    if r == 0:
        return {K*a+b: 1}
    if a:
        base, child, shift = (a-1,b,c), (a-1,b+1,c+1), K
    elif b:
        base, child, shift = (a,b-1,c), (a+1,b-1,c+1), 1
    elif c:
        base, child, shift = (a,b,c-1), (a+1,b+1,c-1), 0
    else:
        return {}
    out = monomial_block(*child, r-1).copy()
    for k, v in monomial_block(*base, r).items():
        out[k+shift] = out.get(k+shift, 0) + v
    return out

def block(F, n, r):
    out = defaultdict(int)
    for k, v in F.items():
        a, b = divmod(k, K)
        for h, w in monomial_block(a, b, n-a-b, r).items():
            out[h] += v*w
    # At weights 1 every one of the n old vertices carries a Catalan forest.
    assert sum(out.values())*(n+2*r) == sum(F.values())*n*comb(n+2*r, r)
    return dict(out)

def switches(F, n):
    together = block(F, n, 2)                   # U+W
    split = {k: 2*v for k, v in together.items()}
    for k, v in F.items():                      # D^2 F = 2 B_2 F - U
        a, b = divmod(k, K)
        c = n-a-b
        for shift, w in ((2*K,b+c), (2,a+c), (0,a+b)):
            if w:
                split[k+shift] -= w*v
    assert split == block(block(F, n, 1), n+1, 1)
    return together, split

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v//g for v in p]

def sturm(p):
    chain = [primitive(p[:]), primitive([j*p[j] for j in range(1,len(p))])]
    while len(chain[-1]) > 1:
        a, b = chain[-2][:], chain[-1]
        lead = b[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            h = a[-1] if lead > 0 else -a[-1]
            a = [v*abs(lead) for v in a]       # positive rescaling preserves signs
            for j, v in enumerate(b):
                a[shift+j] -= h*v
            a = primitive(a)
        if not a:
            break
        chain.append([-v for v in a])
    return chain

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def certificate(p):
    chain = sturm(p)
    q = p
    if len(chain[-1]) > 1:
        from sympy import Poly, Symbol
        f = Poly.from_list(p[::-1], gens=Symbol("t"), domain="ZZ")
        q = [int(v) for v in reversed(f.sqf_part().all_coeffs())]
        chain = sturm(q)
    vm = variations(g[-1]*(-1)**(len(g)-1) for g in chain)
    vz = variations(g[0] for g in chain)
    vp = variations(g[-1] for g in chain)
    return len(q)-1, vm, vz, vp

# Also look for one exact sign-bracket certificate covering every setting
# at a given i. Individual Sturm counts do not depend on finding brackets.
grid = sorted({Fraction(-j*(1 << max(e,0)), 8*(1 << max(-e,0)))
               for e in range(-24,25) for j in range(8,16)} | {Fraction(0)})
common = {}
def sign_at(p, t):
    a, b = t.numerator, t.denominator
    h, power = p[-1], 1
    for v in reversed(p[:-1]):
        power *= b
        h = a*h + v*power
    return (h > 0) - (h < 0)

stats = defaultdict(Counter)
by_splits = defaultdict(Counter)
seen = set()
outcomes = {}
bad = []

def test(F, parts, order, bits):
    assert parts not in seen and sum(parts) == 27
    seen.add(parts)
    rows = defaultdict(Counter)
    for k, v in F.items():
        a, b = divmod(k, K)
        c = 28-a-b
        assert a%2 == 0 and b%2 == c%2 == 1 and c >= 1
        rows[a//2][b//2] += v
    for i in range(2,7):
        row = rows[i]
        p = [row[j] for j in range(max(row)+1)]
        d = len(p)-1
        assert d == 13-i and p[0] > 0 and p == p[::-1]
        sf, vm, vz, vp = certificate(p)
        real, negative = vm-vp, vm-vz
        stats[i][(d,sf,vm,vz,vp)] += 1
        by_splits[sum(bits)].update(rows=1, degree=d, distinct_negative=negative)
        outcomes[order,bits,i] = (sf, real)
        if real < sf:
            bad.append((parts, i, p, sf, vm, vz, vp))
        if i not in common:
            common[i] = {t:s for t in grid if (s := sign_at(p,t))}
        else:
            common[i] = {t:s for t,s in common[i].items() if sign_at(p,t) == s}
        if order == (3,4,5,7) and bits[:3] == (0,0,0) and i == 6:
            print("checkpoint", parts, "i", i, "content", gcd(*p),
                  "primitive ascending coefficients", primitive(p[:]),
                  "squarefree degree and variations at -inf,0,+inf", (sf,vm,vz,vp))

def visit(F, n, remaining, parts=(), order=(), bits=()):
    for r in remaining:
        G = block(F, n, r)
        rest = tuple(s for s in remaining if s != r)
        for bit, H in enumerate(switches(G, n+r)):
            args = (parts+(r,)+((1,1) if bit else (2,)), order+(r,), bits+(bit,))
            if rest:
                visit(H, n+r+2, rest, *args)
            else:
                test(H, *args)

visit({K:1}, 1, (3,4,5,7))
assert len(seen) == 384 and len(outcomes) == 1920
print("compositions", len(seen), "rows", len(outcomes), "Sturm deficits", len(bad))
if bad:
    print("first counterexample (parts,i,ascending P,squarefree degree,V-,V0,V+)", bad[0])
for i in sorted(stats):
    print("i", i, "(degree,squarefree degree,V-,V0,V+) -> frequency", dict(stats[i]))
    runs = []
    for t,s in sorted(common[i].items()):
        if not runs or runs[-1][0] != s:
            runs.append((s, []))
        runs[-1][1].append(t)
    if len(runs) == 14-i:
        pts = [min(group, key=lambda x: (abs(x.numerator)+x.denominator,abs(x)))
               for _,group in runs]
        print("common alternating rational brackets", i, [str(t) for t in pts])
for k in sorted(by_splits):
    print("number of split switches", k, dict(by_splits[k]))
siblings = Counter()
for (order,bits,i),(sf,real) in outcomes.items():
    if bits[-1] == 0:
        sf1,real1 = outcomes[order,bits[:-1]+(1,),i]
        siblings[sf-real,sf1-real1] += 1
print("last-switch sibling pairs (doubleton deficit,split deficit) -> frequency", dict(siblings))
```
