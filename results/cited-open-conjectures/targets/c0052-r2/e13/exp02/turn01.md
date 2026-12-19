```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, factorial, gcd
import sympy as sp

Ns, As, Is = (64, 65), (4, 12, 24), (1, 8, 16)
v = sp.Symbol("v")

# F is homogeneous of degree p+1; the keys are the x and y exponents.
def D(F, p):
    H = defaultdict(int)
    for (x, y), h in F.items():
        z = p + 1 - x - y
        if x: H[x-1, y+1] += x*h
        if y: H[x+1, y-1] += y*h
        if z: H[x+1, y+1] += z*h
    return H

def B(F, p):
    H = D(D(F, p), p+1)
    for (x, y), h in F.items():
        z = p + 1 - x - y
        H[x+2, y] += (y+z)*h
        H[x, y+2] += (x+z)*h
        H[x, y] += (x+y)*h
    assert all(h % 2 == 0 for h in H.values())
    return {k: h//2 for k, h in H.items() if h}

single = [{(1, 0): 1}]
for p in range(65):
    single.append(D(single[-1], p))

P, G = {}, {}
def save(F, n, merges):
    # Independent total from the number of ordered forest attachments.
    num, den = factorial(n), 1
    for p in merges:
        num *= p+4
        den *= 2*(p+2)
    assert sum(F.values())*den == num
    for i in Is:
        d, s = n//2-i, n % 2
        row = tuple(F.get((2*i+1-s, 2*j+s), 0) for j in range(d+1))
        assert row == row[::-1]
        r, g = list(row), []
        for j in range(d//2+1):
            h = r[j]
            g.append(h)
            for k in range(d-2*j+1):
                r[j+k] -= h*comb(d-2*j, k)
        assert not any(r) and min(g) >= 0
        key = n, merges, i
        P[key], G[key] = row, g

def finish(F, p, merges):
    while p < 64:
        F, p = D(F, p), p+1
    save(F, 64, merges)
    save(D(F, 64), 65, merges)

for n in Ns:
    save(single[n], n, ())
positions = sorted(set(As) | {a+b+2 for a in As for b in range(25)})
for q in positions:
    finish(B(single[q], q), q+2, (q,))
for a in As:
    F = B(single[a], a)
    for b in range(25):
        q = a+b+2
        finish(B(F, q), q+2, (a, q))
        if b != 24:
            F = D(F, q)

interaction = Counter()
for n in Ns:
    for a in As:
        for b in range(25):
            q = a+b+2
            for i in Is:
                rows = [P[n, m, i] for m in ((a,q), (a,), (q,), ())]
                h = [x-y-z+w for x,y,z,w in zip(*rows)]
                assert min(h) >= 0, (n,a,b,i,h)
                interaction["rows"] += 1
                interaction["coefficients"] += len(h)
                interaction["strictly positive"] += sum(x > 0 for x in h)
print("Interaction check:", dict(interaction), flush=True)

# Exact Sturm chain: positive-content normalization, and pseudo-division
# by a positive-leading copy of the divisor so no remainder sign is lost.
def prim(f):
    f = list(f)
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    h = gcd(*f)
    return [c//h for c in f]

def negrem(f, g):
    r = list(f)
    b = g if g[-1] > 0 else [-c for c in g]
    while len(r) >= len(b):
        k, t, u = len(r)-len(b), r[-1], b[-1]
        r = [u*c for c in r]
        for j, c in enumerate(b):
            r[j+k] -= t*c
        while r and not r[-1]:
            r.pop()
    return prim([-c for c in r])

def variations(signs):
    s = [x > 0 for x in signs if x]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(f):
    f = prim(f)
    chain = [f]
    g = prim([j*f[j] for j in range(1,len(f))])
    while g:
        chain.append(g)
        f, g = g, negrem(f,g)
    return (len(chain[-1])-1,
            variations([(-1)**(len(h)-1)*h[-1] for h in chain]),
            variations([h[0] for h in chain]),
            variations([h[-1] for h in chain]))

def sqf(f):
    p = sp.Poly.from_list(list(reversed(f)), v, domain=sp.ZZ).sqf_part()
    return list(map(int,reversed(p.all_coeffs())))

# Isolate positive magnitudes w of nonzero gamma roots by integer signs
# of G(-w) on dyadic intervals. No numerical root solver is involved.
def sign_at(g, u, e):
    x, shift = -(u << max(e,0)), max(-e,0)
    h, k = g[-1], 0
    for c in reversed(g[:-1]):
        k += shift
        h = h*x + (c << k)
    return (h > 0) - (h < 0)

def dyad(u,e):
    return Q(u << max(e,0), 1 << max(-e,0))

def isolate(g):
    degree = len(g)-1
    if not degree:
        return []
    m = max(map(abs,g)).bit_length()
    low = abs(g[0]).bit_length()-m-3
    high = m-abs(g[-1]).bit_length()+3
    for depth in range(6):
        intervals = []
        size = 1 << depth
        left = sign_at(g,1,low)
        for k in range(low,high):
            e = k-depth
            for u in range(size,2*size):
                right = sign_at(g,u+1,e)
                if not right:
                    intervals.append((u+1,e,0))
                elif left*right < 0:
                    intervals.append((u,e,left))
                left = right
        if len(intervals) == degree:
            break
    else:
        p = sp.Poly.from_list(list(reversed(g)), v, domain=sp.ZZ)
        roots = p.intervals(eps=sp.Rational(1,2**(80-low)))
        assert len(roots) == degree and all(m == 1 for _,m in roots)
        return [(Q(-b),Q(-a)) for (a,b),_ in reversed(roots)]
    boxes = []
    for u,e,left in intervals:
        if left:
            for _ in range(70):
                u, e = 2*u, e-1
                mid = sign_at(g,u+1,e)
                if not mid:
                    u, left = u+1, 0
                    break
                if mid == left:
                    u += 1
        boxes.append((dyad(u,e),dyad(u+bool(left),e)))
    return boxes

stats, gaps, boxes = Counter(), {}, {}
for (n,merges,i), gamma in G.items():
    key = n,merges,i
    g = prim(gamma)
    if not g:
        stats[len(merges),n,i,"zero row"] += 1
        continue
    order = 0
    while g[0] == 0:
        order += 1
        g.pop(0)
    gd, neg, zero, pos = sturm(g)
    stats[len(merges),n,i,(len(g)-1, order, gd, neg, zero, pos)] += 1
    if gd:
        g = sqf(g)
        _, neg, zero, pos = sturm(g)
    if neg-zero != len(g)-1:
        row = list(P[key])
        sf = sqf(row)
        cert = sturm(sf)
        print("EXCEPTION", key, "P ascending", row, "G ascending", gamma,
              "squarefree P ascending", sf, "Sturm (gcd degree,V-,V0,V+)", cert,
              "distinct real count", cert[1]-cert[3], "squarefree degree", len(sf)-1)
        if cert[1]-cert[3] < len(sf)-1:
            raise SystemExit("Confirmed counterexample; merge positions listed as prefix sizes.")
        raise RuntimeError("Unexpected gamma exception without a row deficit")
    roots = boxes[key] = isolate(g)
    ratios = [(b[0]/a[1], b[1]/a[0]) for a,b in zip(roots,roots[1:])]
    if ratios:
        L, U = min(x for x,y in ratios), min(y for x,y in ratios)
        gaps[key] = L,U,tuple(j+1 for j,(x,y) in enumerate(ratios) if x <= U)

for k,count in sorted(stats.items()):
    print("Sturm", k, count)
print("Sturm tuple = (nonzero-factor degree, ord_0, gcd degree, V(-inf), V(0), V(+inf))")

scale = 10**15
def scaled(L,U):
    return (L*scale).__floor__(), (U*scale).__ceil__()

records = []
classes = Counter()
for n in Ns:
    for a in As:
        for b in range(25):
            q = a+b+2
            for i in Is:
                k = n,(a,q),i
                two, first, second = [gaps[n,m,i] for m in ((a,q),(a,),(q,))]
                delta = (min(first[0],second[0])-two[1],
                         min(first[1],second[1])-two[0])
                signs = tuple("closer" if two[1] < t[0] else
                              "wider" if two[0] > t[1] else "overlap"
                              for t in (first,second))
                classes[n,i,signs] += 1
                records.append((k,(n,a,b,n-a-b-4,i),two,first,second,delta))

print("Spacing comparison vs (first-only, second-only):")
for k,count in sorted(classes.items()):
    print(k,count)

def show(label, group, improvement=False, detail=False):
    idx = 5 if improvement else 2
    if improvement:
        r = max(group,key=lambda t:t[idx][0])
        possible = sum(t[idx][1] >= r[idx][0] for t in group)
    else:
        r = min(group,key=lambda t:t[idx][1])
        possible = sum(t[idx][0] <= r[idx][1] for t in group)
    key, profile, two, first, second, delta = r
    print(label, "(N,a,b,c,i)", profile, "possible extremizers", possible,
          "gap bounds * 10^15 [double,first,second,better-control minus double]",
          [scaled(*x[:2]) for x in (two,first,second,delta)],
          "pair ranks from smallest magnitude", [x[2] for x in (two,first,second)])
    if detail:
        n,(a,q),i = key
        for m,gap in zip(((a,q),(a,),(q,)),(two,first,second)):
            j = gap[2][0]
            print("  prefixes", m, "adjacent root-magnitude boxes",
                  [tuple(map(str,x)) for x in boxes[n,m,i][j-1:j+1]])

for n in Ns:
    for i in Is:
        group = [r for r in records if r[0][0] == n and r[0][2] == i]
        show("Minimum gap",group)
        show("Maximum improvement",group,True)
show("Global minimum gap",records,detail=True)
show("Global maximum improvement",records,True,True)
```
