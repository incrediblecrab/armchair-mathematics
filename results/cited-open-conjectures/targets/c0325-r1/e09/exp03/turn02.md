```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd
from sympy import Matrix, Rational

T = tuple("".join(c) for c in combinations("12345678", 3))
U = frozenset(a for a in T if max(a) <= "6")
F = frozenset(("123", "124", "125", "126"))
A = ("145", "246", "356")

def pair_lines(d):
    t = dict(zip("12345678", (0, -2000, -6000, -4000, -9000, -14000+d, 2000, 4000)))
    rows = {}
    for a in T:
        i,j,k = a
        w = {i:t[k]-t[j], j:t[i]-t[k], k:t[j]-t[i]}
        rows[a] = tuple(w.get(h,0) for h in "345678")
    det = Matrix([rows[a][:4] for a in ("123", *A)]).det()
    spans = defaultdict(set)
    coords = tuple(combinations(range(6), 2))
    for a,b in combinations(T, 2):
        v,w = rows[a],rows[b]
        p = tuple(v[i]*w[j]-v[j]*w[i] for i,j in coords)
        g = gcd(*p)
        assert g
        if next(x for x in p if x) < 0:
            g = -g
        spans[tuple(x//g for x in p)].update((a,b))
    lines = frozenset(frozenset(s) for s in spans.values())
    print("delta", Rational(d,1000), "unscaled wall minor", Rational(det,1000**4),
          "full 56-row line sizes", sorted(Counter(map(len,lines)).items()))
    assert all(s <= U for s in lines if len(s & U) >= 2)
    return lines

def search(lines):
    lookup = {tuple(sorted((a,b))):s for s in lines for a,b in combinations(s,2)}
    def line(a,b):
        return lookup[tuple(sorted((a,b)))]
    assert all(len(line(a,b)) == 2 for a,b in combinations(("123", *A),2))
    # Generate every anchored clique, with no bound from the target sizes.
    def pool(a):
        choices = sorted(b for b in U-F-set(A) if len(line(a,b)) > 2)
        return [frozenset((a,*x)) for k in range(len(choices)+1)
                for x in combinations(choices,k)
                if all(len(line(b,c)) > 2 for b,c in combinations(x,2))]
    pools = [pool(a) for a in A]
    owner_lines = {line(a,b) for a,b in combinations(F,2)}
    others = sorted((s for s in lines-owner_lines if len(s)>2 and s <= U),
                    key=lambda s: "".join(sorted(set("".join(s)))))
    def label(s):
        return "".join(sorted(set("".join(s))))
    assert len({label(s) for s in others}) == len(others)
    ndisjoint = nowners = 0
    subsets, target_bad, uncapped_bad = set(), [], []
    for blocks in product(*pools):
        E = F.union(*blocks)
        if len(E) != 4 + sum(map(len,blocks)):
            continue
        ndisjoint += 1
        if any(len(s & E) != 3 for s in owner_lines):
            continue
        nowners += 1
        subsets.add(E)
        bad = set()
        for s in others:
            counts = [len(s & b) for b in (F,*blocks)]
            if sum(counts) and (sum(x>0 for x in counts)>2 or 1 not in counts):
                bad.add(label(s))
        uncapped_bad.append(bad)
        if all(x<=y for x,y in zip(sorted(map(len,blocks)),(3,4,4))):
            target_bad.append(bad)
    print("anchored clique pools",list(map(len,pools)),
          "disjoint triples of cliques",ndisjoint,
          "after six owner tests",nowners,"distinct selected subsets",len(subsets))
    print("rank-two survivors with/without capacity bounds:",
          (target_bad.count(set()), len(target_bad)), (uncapped_bad.count(set()),len(uncapped_bad)))
    if uncapped_bad and all(uncapped_bad):
        names = tuple(map(label,others))
        cover = next(c for k in range(1,len(names)+1) for c in combinations(names,k)
                     if all(any(s in bad for s in c) for bad in uncapped_bad))
        print("minimum additional quartet cover",cover)
        print("successive remaining counts",
              [sum(not (set(cover[:i]) & bad) for bad in uncapped_bad)
               for i in range(len(cover)+1)])
    return sorted(tuple(sorted(bad)) for bad in target_bad)

left, right = pair_lines(-1), pair_lines(1)
print("identical labeled lines on all 56 rows:", left == right)
print("identical rejection profiles:", search(left) == search(right))
```
