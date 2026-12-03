```python
from itertools import combinations_with_replacement
from math import comb, prod

def construct(r, q, s, z):
    L = r*q - s
    b = ((s - sum(z)) * pow(r-2, -1, q)) % q
    d = [(-b-x + q//2) % q - q//2 for x in z]
    rem = (L - sum(d) - 2*b) % (2*q)
    assert rem in (0, q)
    if rem:
        j = next((i for i in range(r) if d[i]), None)
        if j is None:
            return None
        d[j] += -q if d[j] > 0 else q
    # a_i - c_i = d_i for single-axis and complement counts a_i, c_i.
    a = [max(0, x) for x in d]
    c = [max(0, -x) for x in d]
    pairs, parity = divmod(L - sum(a) - sum(c), 2)
    assert parity == 0 and 0 <= pairs <= sum(q-1-abs(x) for x in d)
    for i in range(r):
        take = min(pairs, q-1-abs(d[i]))
        a[i] += take
        c[i] += take
        pairs -= take
    assert pairs == 0 and sum(a)+sum(c)+s == r*q
    assert all(0 <= v < q for v in a+c)
    assert all((a[i]+sum(c)-c[i]+z[i]) % q == 0 for i in range(r))
    return a, c

for r, qs in [(3,(8,16,32,64)), (5,(16,32,64)), (7,(16,32))]:
    for q in qs:
        filled = blocked = 0
        for s in range(2*r):
            for z in combinations_with_replacement(range(s+1), r):
                if sum(z) < s:
                    continue
                w = construct(r,q,s,z)
                assert (w is None) == all(2*x == s for x in z)
                filled += w is not None
                blocked += w is None
        print("r,q =",r,q,"constructed =",filled,"blocked =",blocked)

# In the minimizing nonzero-tag list from turn 1, take exceptional
# positions 2 and 3 (one-based); their tags agree.
a,c = construct(3,8,2,(0,1,1))
print("one completion at the minimum: a =",a,"c =",c,
      "indexed choices with these counts =",prod(comb(7,v) for v in a+c))
```
