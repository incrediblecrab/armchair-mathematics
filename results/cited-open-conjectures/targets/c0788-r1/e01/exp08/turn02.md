```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import reduce
from math import gcd

# After shearing by the first slope, let g=gcd(m,s1,s2,s3), h=m/g.
# The subgroup of direction sums, in units (2,2g), is C_m x C_h.
# Seek k_i=g*a_i with all a_i of the same parity. Then sum k_i*b_i
# lies in that subgroup for EVERY choice of the four parity representatives.
def count_patterns(h):
    if h % 2 == 0:
        return [(h//2,)*4]
    if h == 3:
        return sorted(set(permutations((0,2,2,2))))
    lo = 2*(h//4)
    r = h % 4
    return sorted(set(permutations((lo,)*(4-r)+(lo+2,)*r)))

def direction_support(m,h,u,k):
    lo = [j*(j+1)//2 for j in k]
    widths = [j*(m-1-j)+1 for j in k]
    # A full interval modulo m gives a full cyclic subgroup. Two or more
    # such subgroups generate the whole group iff their slope differences
    # generate C_h (not necessarily via a single pair).
    wide = [s for s,w in zip(u,widths) if w >= m]
    if wide and reduce(gcd,(s-wide[0] for s in wide), h) == 1:
        return m*h, "full intervals"
    active = [s for s,w in zip(u,widths) if w > 1]
    if not active or reduce(gcd,(s-active[0] for s in active),h) != 1:
        return None, "proper coset"
    S = {(0,0)}
    for s,l,w in zip(u,lo,widths):
        T = [(t%m,s*t%h) for t in range(l,l+min(m,w))]
        S = {((x+a)%m,(y+b)%h) for x,y in S for a,b in T}
    return len(S), "explicit interval sum"

totals = Counter()
exceptions = Counter()
fail = []
for m in range(4,65):
    for g in range(2,m):
        if m%g:
            continue
        h = m//g
        patterns = count_patterns(h)
        for tail in combinations_with_replacement(range(h),3):
            if reduce(gcd,tail,h) != 1:
                continue
            u = (0,)+tail
            ordered = len(set(permutations(tail)))
            for a in patterns:
                k = tuple(g*j for j in a)
                assert sum(k)==2*m and max(k)<m and len({j%2 for j in a})==1
                size,method = direction_support(m,h,u,k)
                if size == m*h:
                    totals[method] += ordered
                    if method == "explicit interval sum":
                        exceptions[m,g,h,size] += ordered
                    break
            else:
                fail.append((m,g,u))
print("m=4..64: certified normalized nonparallel ordered slope triples by method:",dict(totals))
print("explicit finite cases (m,g,h,attained direction-support size):",sorted(exceptions.items()))
print("uncertified:",len(fail),fail[:10])

# Independently recover zero-sum points for an actual tilted core with
# arbitrary, nonstandard punctures, directly using distinct t's.
m,g = 6,2
n = 2*m
b = ((0,0),(7,8),(10,3),(5,11))
s = (0,2,4,2)
u = tuple(z//g for z in s)
for a in count_patterns(m//g):
    k = tuple(g*j for j in a)
    if direction_support(m,m//g,u,k)[0] == m*(m//g):
        break
choices = [list(combinations(range(1,m),j)) for j in k]
for I in product(*choices):
    P = [((x+2*t)%n,(y+2*z*t)%n) for (x,y),z,J in zip(b,s,I) for t in J]
    X,Y = map(sum,zip(*P))
    if X%n == Y%n == 0:
        assert len(set(P))==n
        print("n=12 concrete rejection: b =",b,"s =",s,"selected indices =",I,
              "integer coordinate sums =",(X,Y))
        break
else:
    raise AssertionError("support certificate did not reproduce")
```
