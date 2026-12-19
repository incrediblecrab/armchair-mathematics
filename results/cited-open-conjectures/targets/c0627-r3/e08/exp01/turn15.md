```python
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import xor
from math import comb
from collections import Counter

# Eliminate the repeated-label exceptions WITHOUT the reported 42-term base.
# Two disjoint zero fours suffice. The key is that every 30 terms have a
# zero sum of length 4,8,12,20,24 or 28. Check its two integer congruences
# directly, rather than assuming an integer-valued Ax-Katz extension.
#
# Write F(z)=prod(1-z X^g) in Z[C4^6][z] and expand each factor as
# (1-z)+z(1-X^g). Its k-augmentation terms have scalar polynomial
# z^k(1-z)^(30-k). In the group ring put y_i=1-X^e_i; each product
# of k augmentation elements starts in total degree >=k. Reducing
# y_i^4=4y_i^3-6y_i^2+4y_i costs at least one factor of 2 for each
# two degrees lost. The reduced total degree is <=18. Thus every
# coefficient of those terms is divisible by 2^ceil((k-18)/2) for k>18.
# This argument works for every lift and every target.
def scalar(k, moment):
    return sum((j if moment else 1) * (-1)**(4*j-k) * comb(30-k,4*j-k)
               for j in range(8) if k <= 4*j <= 30)

rows = []
for k in range(31):
    div = 1 << max(0,(k-18+1)//2)
    u, v = div*scalar(k,0), div*scalar(k,1)
    rows.append((u % 2, v % 8))
print("30-term scalar rows (sum N4j mod 2, sum j*N4j mod 8):",Counter(rows))
assert rows == [(0,0)]*31
# At lengths 4j the sign in F is positive. If only length 16 could
# occur, the first row forces N16 odd while the second forces it even.
print("hypothetical N16 residues satisfying both rows:",
      [a for a in range(8) if (1+a)%2 == 0 and 4*a%8 == 0])

# With two disjoint zero fours reserved, apply this result to any 30
# of the remaining 38 indices. At block length 4 there are now three
# zero fours; at 8 there are disjoint zero four and eight. In both
# cases use the 34-term {16,24} guarantee. At 12 use the disjoint
# 26-term {8,16,24} guarantee. Verify every resulting length branch.
def subset28(blocks):
    return any(sum(e)==28 for k in range(len(blocks)+1)
               for e in combinations(blocks,k))

for l in (4,8,12,20,24,28):
    forced = ((16,24) if l==4 else (16,24) if l==8 else
              (8,16,24) if l==12 else (0,))
    # At l=8, set aside just ONE of the zero fours with the zero eight.
    reserved = (4,l) if l==8 else (4,4,l)
    unused = 46-sum(reserved)
    if l in (4,8):
        assert unused >= 34
    if l == 12:
        assert unused >= 26
    assert all(subset28(reserved+(j,)) for j in forced)
    print("two zero fours: new block",l,"reserved",reserved,
          "unused",unused,"sufficient disjoint lengths",forced)

# Classify the only new label ranks requiring attention. If two
# zero fours do not already occur among the whole pairs, exactly
# ONE label repeats, either twice or three times.
# After deleting two copies, failure of the disjoint-4+8 test requires
# a four-XOR-free multiset in the SAME affine flat. These maxima were
# enumerated in turn 14. Also use the exact affine-plane four-XOR in
# the single borderline case m=6,d=2.
four_free_max = (3,4,5,6,8,9,11)
residual = []
for m in range(3,12):
    compatible = []
    for mult in (2,3):
        sites = m-mult+1
        for d in range(7):
            if not d+1 <= sites <= 1 << d or m-2 > four_free_max[d]:
                continue
            if (m,mult,d)==(6,3,2):
                after = (0,1,2,3)  # all four sites, after deleting the double
                assert reduce(xor,after)==0
                continue
            compatible.append((mult,d))
            if m <= 6:
                old_proof = d >= (m-1)//2 and (m != 6 or d >= 3)
            else:
                old_proof = d >= 3 and not (m>=9 and d==3) and not (m==11 and d==4)
            if not old_proof:
                residual.append((m,mult,d))
    print("pairs",m,"possible (repeated multiplicity, affine rank) after cuts",compatible)
print("remaining exceptional triples",residual)
assert residual == [(3,3,0)]

# m=3, three identical labels: reserve two of the three whole pairs
# as a zero four. The 40 leftover parities are distinct. Some nonzero
# direction v occurs on >=13 disjoint edges. Write each actual pair
# sum as v_lift + 2*b_i. Four XOR-zero b_i then give a zero eight,
# since 4*v_lift=0. Distinctness of the b_i is NOT required.
n = 40
edges = (comb(n,2)+62)//63
assert edges > max(four_free_max)
print("m=3 last case: distinct leftovers",n,"edges",comb(n,2),
      "directions",63,"guaranteed parallel pairs",edges,
      "largest four-XOR-free label multiset",max(four_free_max))
print("Repeated-label exceptions closed without s24(C4^6)=42.")
```
