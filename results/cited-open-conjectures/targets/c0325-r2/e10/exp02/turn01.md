```python
from fractions import Fraction
from itertools import product, combinations
from collections import Counter

def subsets(s):
    v = sorted(s)
    for k in range(len(v) + 1):
        for t in combinations(v, k):
            yield frozenset(t)

# Enumerate ALL integer blue completions for given normalized red sets.
# There is no search window on C or D.
def completions(p, A, B):
    q = p - 1
    def ds(c):
        return {c + q*a for a in A} ^ {p*c - q*b for b in B}
    def cs(d):
        return ({d - q*a for a in A} ^
                {(d + q*b)//p for b in B if (d + q*b) % p == 0})

    grid = [(a+b, p*a+b) for a, b in product(A, B)]
    # The origin forces 0 into exactly one of C,D. T contains 0; O does not.
    for zero_in_C in (True, False):
        possO, possT = (ds, cs) if zero_in_C else (cs, ds)
        edges = grid if zero_in_C else [(d, c) for c, d in grid]
        pool = possO(0)
        ttop, otop = max(edges)
        if otop not in pool:
            pool &= possO(ttop)
        eligible = {o: possT(o) for o in pool}
        for O in subsets(pool):
            if not O:
                continue
            on = {t for t, o in edges if o not in O}
            off = {t for t, o in edges if o in O}
            if on & off:
                continue
            allowed = set.intersection(*(eligible[o] for o in O)) - off
            if on <= allowed:
                for extra in subsets(allowed - on):
                    T = frozenset(on | extra)
                    yield (T, O) if zero_in_C else (O, T)

def predicted(p, A, B):
    if p != 2:
        return set()
    ans = set()
    for swap, S, short in ((False, A, B), (True, B, A)):
        L = max(S)
        if short != {0} or not L or (swap and L % 2):
            continue
        core = {s for s in S if 2*s != L}
        if core != {L-s for s in core}:
            continue
        middles = [set()]
        if L % 2 == 0 and L//2 not in S:
            middles.append({L//2})
        for mid in middles:
            long = frozenset(core | mid)
            ans.add((frozenset({L//2}), long) if swap
                    else (long, frozenset({L})))
    return ans

N = 6
red = [s | {0} for s in subsets(range(1, N+1))]
for p in (2, 3, 4, 5, 6, 7):
    count = Counter()
    for A, B in product(red, repeat=2):
        got = set(completions(p, A, B))
        expected = predicted(p, A, B)
        assert got == expected, (p, A, B, got ^ expected)
        for C, D in got:
            count["0 in C" if 0 in C else "0 in D"] += 1
            q = p-1
            blue_hits = {(0,a+b) for a,b in product(A,B) if a+b in C}
            blue_hits |= {(1,p*a+b) for a,b in product(A,B) if p*a+b in D}
            red_hits = {(0,(d-c)//q) for c,d in product(C,D)
                        if (d-c)%q == 0 and (d-c)//q in A}
            red_hits |= {(1,(p*c-d)//q) for c,d in product(C,D)
                         if (p*c-d)%q == 0 and (p*c-d)//q in B}
            count["all colored lines unsafe"] += (
                len(blue_hits) == len(C)+len(D) and
                len(red_hits) == len(A)+len(B))
    print("p", p, "normalized red pairs", len(red)**2,
          "nice completions", sum(count[k] for k in ("0 in C","0 in D")),
          "by origin", (count["0 in C"],count["0 in D"]),
          "all unsafe", count["all colored lines unsafe"], flush=True)

# Unbounded periodic positive control: X=6n-1, A=C=[0,X] with residue 1
# modulo 3 removed, B={0}, D={X}, p=2. Exact affine sweep and antipodes.
def control(n):
    X = 6*n-1
    A = [a for a in range(X+1) if a%3 != 1]
    d = len(A)+1  # both nonsingleton part sizes
    lines = [(0,0)] + [(1,c) for c in A] + [(2,X)]
    m = 2*d+1
    full = (1 << m)-1
    events = set(map(Fraction,A))
    for (s,c),(r,e) in combinations(lines,2):
        if s != r:
            events.add(Fraction(c-e,s-r))
    ev = sorted(events)
    samples = [ev[0]-1] + [(a+b)/2 for a,b in zip(ev,ev[1:])] + [ev[-1]+1]
    upper = set()
    for x in samples:
        mask = sum(1 << i for i,a in enumerate(A) if x>a)
        upper.add(mask)
        for _,j in sorted((c-s*x,j) for j,(s,c) in enumerate(lines,len(A))):
            mask |= 1 << j
            upper.add(mask)
    regions = upper | {full ^ h for h in upper}
    target = Counter(i+j+k for i in range(d+1) for j in range(d+1)
                     for k in (0,1))
    assert len(regions) == sum(target.values()) == 2*(d+1)**2
    matches = [b for b in sorted(upper)
               if Counter((b^h).bit_count() for h in regions) == target]

    def joins(b):
        masks = sorted((b^h for h in regions), key=lambda h:(h.bit_count(),h))
        filters = [sum(1 << j for j,v in enumerate(masks) if u & v == u)
                   for u in masks]
        for i, f in enumerate(filters):
            for g in filters[:i]:
                both = f & g
                first = (both & -both).bit_length()-1
                if both != filters[first]:
                    return False
        return True
    good = next((b for b in matches if joins(b)), None)
    print("control n", n, "part sizes", (1,d,d), "affine bases", len(upper),
          "polynomial matches", len(matches), "first lattice match", good,
          "all unordered distinct pairs at that base", len(regions)*(len(regions)-1)//2,
          flush=True)
    assert good is not None

for n in (1,2,3,4):
    control(n)
```
