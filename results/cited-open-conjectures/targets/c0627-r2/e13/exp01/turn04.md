```python
from collections import Counter
from functools import cache
from itertools import combinations

# After matching 2h heavy labels in their affine h-flat, translate that
# flat to a linear space. Selecting 2h of the 4h reserved triple packets
# cancels any element of W=3H. In A=C9^(5-h) + C3^h we therefore need
# exactly 45-6h terms from 85-12h. Every additional inside packet is a
# known zero triple in A. Test how many such packets actually suffice.
@cache
def forced(h, free, blocks):
    target = 45 - 6*h
    sums = 1
    for b in blocks:
        sums |= sums << b
    if (sums >> target) & 1:
        return True

    # Tag terms by 1 in C_tag. Olson forces one of these lengths from
    # exactly D(A x C_tag) terms. For a known zero block, both pieces
    # of a proper split are zero. Every possible outcome must succeed.
    for tag in (27, 9, 3):
        D = 40 - 6*h + tag
        lengths = range(tag, D+1, tag)
        if free >= D and all(
            forced(h, free-b, tuple(sorted(blocks+(b,)))) for b in lengths
        ):
            return True
        for B in set(blocks):
            if B <= D:
                continue
            rest = list(blocks)
            rest.remove(B)
            if all(forced(h, free, tuple(sorted(rest+[b,B-b]))) for b in lengths):
                return True
    return False

minimum = {}
for h in range(6):
    for p in range((85-12*h)//3+1):
        if forced(h, 85-12*h-3*p, (3,)*p):
            minimum[h] = p
            break
print("Minimum extra inside packets sufficient by tagged block extraction"
      " alone (missing rank means no certificate):", minimum)

# Two especially short proofs to cross-check independently of recursion.
# h=3: D(A x C27)=49; from 49 terms the only possible length is 27.
# h=4: set aside ONE zero triple, leaving 34. D(A x C9)=25. A 25-term
# extraction gives 9 or 18; after a 9 there are still 25, so 18 is forced
# directly or as 9+9. Adjoin the triple to obtain the required 21.
assert minimum[3] == 0 and minimum[4] <= 1

def parts(n, total, cap):
    if not n:
        if not total:
            yield ()
        return
    for x in range(min(cap,total-n+1), (total+n-1)//n-1, -1):
        for rest in parts(n-1,total-x,x):
            yield (x,)+rest

patterns = [m for m in parts(13,85,8)
            if m[0]==8 and sum(x//3 for x in m)<=22]
assert len(patterns)==141

def status(m, h, out):
    H = sum(x>=6 for x in m)
    if H < 2*h:
        return "too few heavy labels"
    po = sum(x//3 for x in out)
    pi = sum(x//3 for x in m)-po
    if pi >= 14+2*h:
        return "flat"
    if pi >= 10+2*h and 85-sum(out) >= 55+6*h:
        return "inside ternary lemma"
    if h==4 and pi>=18 and po>=2:
        return "mixed ternary lemma"
    if h in minimum and pi >= 4*h+minimum[h]:
        return "matched reserve + tagged blocks"
    return "not certified"

closed = Counter()
byrank = Counter()
rank4miss = Counter()
for m in patterns:
    H = sum(x>=6 for x in m)
    P = sum(x//3 for x in m)
    light = m[H:]
    outs = {s for k in range(len(light)+1) for s in combinations(light,k)}
    good = []
    for h in range(6):
        misses = [s for s in (outs if h<5 else [()])
                  if status(m,h,s) in ("too few heavy labels","not certified")]
        if not misses:
            byrank[H,h] += 1
        elif h==4 and H>=8:
            rank4miss.update((H, P, sum(x//3 for x in s)) for s in misses)
        good.append(not misses)
    if all(good):
        closed[H,P] += 1
for H in range(7,12):
    print("heavy count, patterns, certified at fixed ranks 0..5:", H,
          sum(sum(x>=6 for x in m)==H for m in patterns),
          [byrank[H,h] for h in range(6)])
print("certified at every placement and lift:", sorted(closed.items()),
      "total", sum(closed.values()))
print("rank-four misses with >=8 heavy labels, keyed by"
      " (heavy,total packets,outside packets); counts are pattern/outside"
      " multiset pairs:", sorted(rank4miss.items()))
```
