```python
from itertools import permutations
from collections import Counter

E, T, L = 1023, 764, 5
cols = tuple(range(8, 16)) + (1, 2)
bits = lambda f: [i for i in range(10) if f >> i & 1]
sub = lambda f, g: f & g == f
span = [frozenset({0})]
for f in range(1, E + 1):
    i = (f & -f).bit_length() - 1
    v = span[f ^ (1 << i)]
    span.append(v | {x ^ cols[i] for x in v})
rank = [f.bit_count() - 4 + len(span[E ^ f]).bit_length() - 1 for f in range(E + 1)]
cl = [sum(1 << i for i in range(10) if rank[f | (1 << i)] == rank[f]) for f in range(E + 1)]
flats = [f for f in range(E + 1) if cl[f] == f]
Ks = [f for f in flats if rank[f] == 2 and sub(f, 271) and cl[f | 3] == 271]
assert cl[260] in Ks and cl[L] == L and rank[L] == 2

orbit = set()
stabilizer = 0
for images in permutations(cols, 4):
    phi = [0]
    for v in images:
        phi += [x ^ v for x in phi]
    if len(set(phi)) != 16 or {phi[x] for x in cols} != set(cols):
        continue
    perm = [1 << cols.index(phi[x]) for x in cols]
    act = lambda f: sum(perm[i] for i in bits(f))
    if act(T) == T and act(L) == L:
        stabilizer += 1
        orbit.add(act(15))
print("flat counts by rank", sorted(Counter(rank[f] for f in flats).items()))
print("cl(260), K masks, stabilizer order, orbit of 15:", cl[260], Ks, stabilizer, sorted(orbit))

cuts = []
for p in flats:
    for b in flats:
        if sub(p, b) and rank[b] == rank[p] + 2:
            mid = [g for g in flats if p != g != b and sub(p,g) and sub(g,b)]
            assert sum((g ^ p).bit_count() for g in mid) == (b ^ p).bit_count()
            cuts.append((p,b,mid))
def slack(h,p,b,mid):
    return h[b] + (len(mid)-1)*h[p] - sum(h[g] for g in mid)
def U(k):
    return [int(sub(k,f)) for f in range(E+1)]
def heights(O):
    return [2*max(0,(f&T).bit_count()-1) + int(f in O) for f in range(E+1)]
for O in sorted({(15,),tuple(sorted(orbit))},key=len):
    h = heights(O)
    deficits = [(p,b,mid,slack(h,p,b,mid)) for p,b,mid in cuts if slack(h,p,b,mid)<0]
    print("O",O,"base gap-two deficits",len(deficits),deficits[:16])
    for k in Ks:
        hk,hl = U(k),U(L)
        coeffs = [(p,b,c,slack(hk,p,b,m),slack(hl,p,b,m)) for p,b,m,c in deficits]
        print(" K",k,"slacks (const,s,t):",sorted(Counter(x[2:] for x in coeffs).items()),
              "first irreparable cut",next((x for x in coeffs if x[3:]==(0,0)),None))
```
