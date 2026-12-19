```python
from collections import Counter
from math import comb

# A 64-sum is also fatal at length 635. After reserving it, the 571
# remaining terms, with length coordinate in C_256, meet D=571.
# This gives a 256- or 512-sum. Factor it into minimal zero-sums with
# length coordinate in C_64. Each factor has length <= D(C_64^6)=379,
# hence length 64*j with 1 <= j <= 5. Check every possible partition.
def partitions(n, top):
    if n == 0:
        yield ()
    for j in range(1, min(n, top) + 1):
        for p in partitions(n-j, j):
            yield (j,) + p

assert 635-64 == 1+5*63+255 and (1+6*63)//64 == 5
for n in (4, 8):
    outcomes = Counter()
    for p in partitions(n, 5):
        sums = 1
        for j in p:
            sums |= sums << j
        outcome = tuple(j for j in (4, 5) if sums >> j & 1)
        assert outcome
        outcomes[outcome] += 1
    print("reserved 64; partition certificates:", n, sorted(outcomes.items()))

# Thus we only need reduced tables avoiding BOTH 32 and 160. Do not
# assume that an unspecified earlier exhaustion covers the reduction.
# Test all lengths possible before that exhaustion, including 315..317.
# Handle arbitrary quotient sites and the following two conditions:
# (i) both labels have equal parity at every site; OR
# (ii) the six within-site differences generate a cyclic subgroup mod 32.
# No restriction on the first label at any site, even after reduction.
#
# b_i >= 32 immediately gives a reduced 32-sum. For all remaining
# capacities retain both ordered formal types, b_i <= 31. Call a site
# rich if both b_i >= 16. If a rich difference is even coordinatewise,
# 16 of each type give a 32-sum. Otherwise its difference has order 32.
#
# For (ii), try 32 terms from each of five sites. Their base contributions
# 32*g vanish. In a selected rich site the second-type count ranges from
# 32-b0 through b1, an interval of width b0+b1-32. Two such sites whose
# widths sum to >=31 cover their common cyclic group, regardless of shifts
# or the choice of its generators. Verify the complete two-interval test.
full = (1 << 32)-1
tests = 0
for w in range(31):
    for v in range(31):
        if w+v < 31:
            continue
        for u in range(1, 32, 2):  # normalize first generator to 1
            mask = 0
            for j in range(v+1):
                for i in range(w+1):
                    mask |= 1 << ((i+j*u) % 32)
            assert mask == full
            tests += 1
print("exact two-site cyclic sumsets verified:", tests)

# Enumerate all six-site reduced capacity tables, weighted by the
# number of ordered formal splits. d=62-b0-b1 is the site deficit.
# Select all rich sites, except omit the last if all six are rich.
# Fill to five using other sites of size >=32. Track the MINIMUM total
# width over merged states; it bounds the sum of the two largest widths
# from below by ceil(2*total_width/number_of_selected_rich_sites).
site = Counter()
for b0 in range(32):
    for b1 in range(32):
        d = 62-b0-b1
        rich = int(min(b0,b1) >= 16)
        usable = int(b0+b1 >= 32)
        site[d,rich,usable] += 1

dp = {(0,0,0): (1,0)}
for i in range(6):
    nxt = {}
    for (D,R,A),(ways,W) in dp.items():
        for (d,r,a),mult in site.items():
            if D+d > 60:
                continue
            key = (D+d,R+r,A+a)
            inc = 30-d if r and not (i == 5 and R == 5) else 0
            old, best = nxt.get(key, (0,10**6))
            nxt[key] = old+ways*mult, min(best,W+inc)
    dp = nxt

for B in range(312,318):
    E = 635-2*B
    bounded = 0
    by_rich = Counter()
    min_two = 100
    min_usable = 6
    for (d,r,a),(ways,W) in dp.items():
        if d != 372-B:
            continue
        bounded += ways
        by_rich[r] += ways
        min_usable = min(min_usable,a)
        assert a >= 5 and r >= 3
        s = min(r,5)
        two = (2*W+s-1)//s
        min_two = min(min_two,two)
        assert two >= 31
    all_b = comb(B+11,11)
    assert bounded == sum((-1)**j*comb(12,j)*comb(B-32*j+11,11)
                          for j in range(min(12,B//32)+1))
    print("B, E:", B,E, "ordered b with a forced pure 32-sum:", all_b-bounded,
          "bounded b by rich-site count:", sorted(by_rich.items()),
          "min usable sites:", min_usable, "two-width lower bound:", min_two,
          "epsilon lifts per ordered b:", comb(12,E))

# Scope diagnostic: without (i) or (ii), identify exactly what this
# test requires of a survivor, rather than assuming cyclic differences.
print("Remaining necessary conditions without a specified kernel:",
      "all b_i<=31; every rich difference has order 32;",
      "the reduced differences must generate a noncyclic subgroup.")
```
