```python
from fractions import Fraction as Q
from math import factorial

target, control = Q(89, 325), Q(2789, 6480)
N = 52
fac = [factorial(n) for n in range(N + 1)]
rows = []
control_types = []

for n in range(5, N + 1):
    ks = range(2, (89*n - 1)//325 + 1)
    if not ks:
        continue
    D = [0] * (ks[-1] + 1)
    def visit(rem, least, parts, z, mask):
        if not rem:
            if (n - len(parts)) % 2 == 0:
                w = fac[n] // z
                for k in ks:
                    if not (mask >> k) & 1:
                        D[k] += w
                        if (n, k) == (9, 2):
                            control_types.append((parts, w))
            return
        for j in range(least, rem + 1):
            visit(rem-j, j, parts+(j,), z*j*(1+parts.count(j)), mask | (mask << j))
    visit(n, 1, (), 1, 1)
    rows.extend((Q(2*D[k], fac[n]), n, k) for k in ks)

smallest = min(v for v,n,k in rows)
print("finite scan:", len(rows), "pairs; all minimizers:",
      [(n,k,str(v)) for v,n,k in rows if v == smallest])
print("control deranging types and sizes:", control_types)
assert smallest == control and sum(w for _,w in control_types) == 78092

# p[m] = S_m probability that all cycles have length > k.
# Deleting the last letter either shortens a cycle, or removes an entire
# (k+1)-cycle. The normalized recurrence is a convex combination.
def rough(k, mmax):
    p = [Q(1)] + [Q(0)]*k
    for m in range(k+1, mmax+1):
        p.append(((m-1)*p[m-1]+p[m-k-1])/m)
    return p

# A block of k+1 consecutive values >= c propagates to all later m.
for k, first, c in [(2,6,Q(2,9)), (3,8,Q(5,32))]:
    block = rough(k,first+k)[first:]
    assert len(block) == k+1 and min(block) == c
    print("k, first m, base block, minimum:", k,first,list(map(str,block)),c)
# For all k, the block m=k+1,...,2k+1 consists of 1/m (only an m-cycle).
# Hence p[m] >= 1/(2k+1) for every m>=k+1.

# Count only permutations with s<k letters on cycles of lengths <=k.
# For s>=2 the small side freely balances parity, giving p[n-s] in A_n.
# s=0,1 together give >= 2*(n-1)/n * p[n-1]: insert the last letter
# into any odd long-cycle permutation on n-1 letters to get an even one;
# all even long-cycle permutations on n-1 letters count in the s=1 term.
# Thus delta >= (k-2/n)*c when p[n-s]>=c for 1<=s<k.
n0 = N+1
tail = [(2-Q(2,n0))*Q(2,9), (3-Q(2,n0))*Q(5,32),
        (4-Q(2,n0))/9]
# Third entry is the k>=4 bound: (k-2/n)/(2k+1) increases in both n and k.
print("n>=53 lower bounds for k=2, k=3, k>=4:", list(map(str,tail)))
print("worst tail bound minus finite minimum:", min(tail)-control)
print("global eligible minimum minus target:", control-target)
assert min(tail) > control > target
```
