```python
from fractions import Fraction as Q
from itertools import product
from collections import Counter

word = [(-1,-1,-1), (-2,-2,-2), (1,1,2), (-1,-1,-2),
        (1,2,1), (0,0,-1), (2,1,1)]
rows = list(zip(*word))
m = len(word)
full = (1 << m) - 1

S = {(0,)*6}
for t, col in enumerate(word, 1):
    T = set()
    for d, j in product(sorted(S), range(3)):
        e = list(d)
        for i, x in enumerate(col):
            if x:
                e[2*i+abs(x)-1] += (1 if x > 0 else -1)*(1-3*(i == j))
        if t == m:
            print("last recipient", j+1, "from", d, "to", tuple(e))
        if all(-2 <= v <= 2 for v in e) and (2,2) not in zip(e[::2],e[1::2]):
            T.add(tuple(e))
    S = T
    print("rounded prefix", t, "states", len(S))
assert not S

# For ratio h=H/L>1, each tripled repair slack divided by L is a+b*h.
def forms(row, mask):
    D = [0,0]
    repair = 0
    out = []
    for t, x in enumerate(row):
        own = (mask >> t) & 1
        if x:
            D[abs(x)-1] += (1 if x > 0 else -1) * (1-3*own)
            if (x > 0 and not own) or (x < 0 and own):
                repair = max(repair, abs(x))
        out.append((3*(repair == 1)-D[0], 3*(repair == 2)-D[1]))
    return tuple(out)

def direct_slacks(row, mask, h):
    total = held = repair = 0
    result = []
    for t, x in enumerate(row):
        own = (mask >> t) & 1
        v = (0, h.denominator, h.numerator)[abs(x)] * ((x > 0)-(x < 0))
        total += v
        held += own*v
        repair = max(repair, -v if own else v)
        result.append(3*(held+repair)-total)
    return tuple(result)

all_forms = []
menus = []
for i, row in enumerate(rows):
    F = [forms(row, mask) for mask in range(full+1)]
    all_forms.append(F)
    roots = {Q(-a,b) for chain in F for a,b in chain if b and Q(-a,b) > 1}
    cuts = sorted(roots | {Q(1), Q(2)})
    probes = sorted(set(cuts[1:] + [(l+r)/2 for l,r in zip(cuts,cuts[1:])]
                       + [cuts[-1]+1]))
    M = {}
    for h in probes:
        valid = []
        for mask, chain in enumerate(F):
            slacks = tuple(a*h.denominator+b*h.numerator for a,b in chain)
            assert slacks == direct_slacks(row,mask,h)
            if min(slacks) >= 0:
                valid.append(mask)
        M[h] = frozenset(valid)
    menus.append(M)
    print("row", i+1, "roots >1", [str(x) for x in sorted(roots)],
          "cells tested", len(M), "distinct menus", len(set(M.values())))

def union_counts(A,B):
    return Counter(a|b for a in A for b in B if not (a&b))

def partition_count(U,C):
    return sum(U[full^c] for c in C)

for label, keep in [("1<h_i<2", lambda h: h<2), ("all h_i>1", lambda h: True)]:
    freq = Counter()
    for h1,A in menus[0].items():
        if not keep(h1): continue
        for h2,B in menus[1].items():
            if not keep(h2): continue
            U = union_counts(A,B)
            for h3,C in menus[2].items():
                if keep(h3):
                    count = partition_count(U,C)
                    freq[count] += 1
                    if count == 0:
                        print("FULL MASK UNREACHABLE:", tuple(map(str,(h1,h2,h3))),
                              "row menu sizes", len(A),len(B),len(C))
    print(label, "cell triples", sum(freq.values()), "unreachable", freq[0],
          "min/max fair maps", min(freq), max(freq))

common = [frozenset.intersection(*M.values()) for M in menus]
print("maps fair for ALL three independent ratios >1:",
      partition_count(union_counts(*common[:2]),common[2]))
winners = [(a,b,full^(a|b)) for a in sorted(common[0]) for b in sorted(common[1])
           if not a&b and full^(a|b) in common[2]]
if winners:
    masks = winners[0]
    print("universal witness recipients",
          tuple(next(i+1 for i,M in enumerate(masks) if M & (1<<t)) for t in range(m)))
    for i,mask in enumerate(masks):
        chain = all_forms[i][mask]
        assert all(a+b >= 0 and b >= 0 for a,b in chain)
        print("row", i+1, "prefix slack coefficients (a,b)", chain)
h = Q(3,2)
print("L=2,H=3 fair maps", partition_count(
    union_counts(menus[0][h],menus[1][h]),menus[2][h])
    if all(h in M for M in menus) else
    sum(all(min(direct_slacks(row, sum(1<<t for t,j in enumerate(w) if j==i),h)) >= 0
            for i,row in enumerate(rows)) for w in product(range(3),repeat=m)))
```
