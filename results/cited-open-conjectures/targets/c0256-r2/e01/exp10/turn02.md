```python
from collections import Counter
from fractions import Fraction

# A consecutive pair of set bits r-1,r at positive anchor b=1 forces
# x,2x,6x,12x into A for x=6*3**r. Check the normalized odd parts
# over the integers, so the identities also hold modulo every M.
for r in range(1, 63):
    x = 6 * 3**r
    for v, j, k in [(x, 1, r), (2*x, 2, r-1),
                    (6*x, 2, r), (12*x, 3, r-1)]:
        assert v == 2**j * 3**j * 3**k
print("forced-even-residue identities verified for all r=1..62")
print("weight 42 forces an adjacent pair:", 42 > 32)

# For odd z, bit i records membership of z+i*x. Three consecutive
# ones give B_3(x,x,z+i*x); ones at 0,6,12 give B_3(6*x,6*x,z).
progressions = [7 << i for i in range(11)] + [(1 << 0) | (1 << 6) | (1 << 12)]
free_by_weight = Counter()
heavy, heavy_with_cube = 0, 0
for mask in range(1 << 13):
    weight = mask.bit_count()
    has_cube = any(mask & triple == triple for triple in progressions)
    if not has_cube:
        free_by_weight[weight] += 1
    if weight >= 9:
        heavy += 1
        heavy_with_cube += int(has_cube)

cap = max(free_by_weight)
odd_density = Fraction(42, 64)
mean_weight = 13 * odd_density  # each shift permutes the odd residues
print("cube-avoiding windows by weight:", sorted(free_by_weight.items()))
print("weight >=9 windows, with forced cube:", heavy, heavy_with_cube)
print("maximum avoiding weight, actual mean:", cap, mean_weight)
print("odd-density cap, family odd density:", Fraction(cap, 13), odd_density)
print("all M=2^m, m>=8 and all negative units excluded:", mean_weight > cap)
```
