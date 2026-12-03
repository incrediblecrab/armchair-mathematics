```python
from math import comb, isqrt

H = 56

def iroot(x, n):
    lo, hi = 0, 1 << ((x.bit_length() + n - 1) // n)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**n <= x:
            lo = mid
        else:
            hi = mid
    return hi if hi**n <= x else lo

bench = [i for i in range(57) if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("benchmark", len(bench), bench)

# Two independent pairs strengthen the omission cap without changing the sieve.
# S=P/w; v is the second-heaviest weight. Seven same-color folded roots
# have a pair whose difference D >= b*w*S^(3/7): every suffix bit agrees
# in at least 9 of 21 pairs. Separately, seven folded roots agree at v,
# giving a folded difference z >= b*w*v*(S/v)^(3/7).
# D*z <= 2*q*H, hence kappa^7*w^8*v^4 <= 112^7*P.
# The omission choice always has t <= v, including the two-bit option.
assert comb(7, 2) - 3*4 == 9
for kap in (1, 2):
    P = (56 * 112**11) // kap**12
    joint = 112**7 * P // kap**7
    t4 = iroot(P // 15015, 5)
    t5 = iroot(P // 1155, 4)
    t_joint = iroot(joint, 12)
    print("kappa, Pcap, four-bit tcap, five-bit tcap, joint tcap:",
          kap, P, t4, t5, t_joint)
    for t in (1, 31, 127, 509, t_joint):
        wmax = min(112*t//kap, iroot(joint//t**4, 8))
        print("  t, wmax:", t, wmax)
```
