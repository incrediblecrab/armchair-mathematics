```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter

# Center the rows of V at w=sum(v): a_i=v_i-w. Since r=1 mod 3,
# sum(a)=0. The epsilon=0 target is now (integer length 1, residue 0);
# the epsilon=1 target is (0,h), h=V^T(1-g) != 0, unchanged.
P = tuple(product(range(3), repeat=2))
A, B = (1, 0), (0, 1)
def det(x, y):
    return (x[0]*y[1] - x[1]*y[0]) % 3
def diff(x, y):
    return tuple((a-b) % 3 for a,b in zip(x,y))

# By Cauchy-Binet, two pivot rows have both independent u's and
# independent original v's. Their centered rows are distinct. A zero
# centered pivot gives an immediate epsilon=0 hit (delta=1). Opposite
# centered pivots give a hit (delta=2,-1), using independent u's.
# Thus normalize the centered pivots to A,B by GL(2,3).
#
# If two centered rows differ by +/-h, their epsilon=1 d's must differ
# at ALL nine t, or opposite deltas of equal size realize h. The zero
# sets of u.t+g have sizes 0,3,9; complementary sets must have sizes
# 0 and 9. Thus neither row can be active (u != 0). In particular
# all rows in the h-cosets of A,B equal A,B respectively. In the
# remaining coset at most two distinct values occur, both inactive if
# there are two. Normalize the sign of h, and exchange pivots if needed.

@lru_cache(None)
def hit(points, ns, modes):
    # Modes: 0=all d=2; 1=all d=1; 2=one d=2 and the rest d=1.
    # Return exact reachability. At a repeated point the mixed integer
    # sumset is the full interval as soon as one d=1 occurs.
    options = []
    for n,m in zip(ns, modes):
        if m == 0:
            s = range(-2*n, 2*n+1, 2)
        elif m == 1:
            s = range(-n, n+1)
        else:
            assert n >= 2
            s = range(-n-1, n+2)
        options.append(sorted(s, key=abs))
    # The last coefficient is determined by the integer length.
    order = sorted(range(len(ns)), key=lambda j: len(options[j]))
    last = order.pop()
    allowed = set(options[last])
    x,y = points[last]
    for coeff in product(*(options[j] for j in order)):
        z = 1-sum(coeff)
        if z not in allowed:
            continue
        if ((z*x+sum(c*points[j][0] for c,j in zip(coeff,order))) % 3 == 0
            and (z*y+sum(c*points[j][1] for c,j in zip(coeff,order))) % 3 == 0):
            return True
    return False

def compositions(n,k):
    if k == 1:
        if n >= 1:
            yield (n,)
    else:
        for i in range(1,n-k+2):
            for tail in compositions(n-i,k-1):
                yield (i,)+tail

survivors = []
for r in (7,10,16,19):
    tally = Counter()
    for h in (A, (1,1)):  # B symmetric to A; A-B impossible.
        rest = [p for p in P if det(diff(p,A),h) and det(diff(p,B),h)]
        for size in (0,1,2):
            for extra in combinations(rest,size):
                pts = (A,B)+extra
                for ns in compositions(r,len(pts)):
                    if any(sum(n*p[j] for p,n in zip(pts,ns)) % 3 for j in (0,1)):
                        continue
                    tally["centered profiles"] += 1
                    # Independent pivot u's realize each of these three
                    # d-patterns. For each pattern, let every other row
                    # choose d adversarially, independently even across t.
                    # Test only inclusion-minimal per-point sumsets.
                    for da,db in ((1,1),(1,2),(2,1)):
                        modes = []
                        for i,n in enumerate(ns):
                            if i < 2:
                                d = (da,db)[i]
                                modes.append((1,) if d == 1 else
                                             ((0,2) if n >= 2 else (0,)))
                            else:
                                modes.append((0,) if size == 2 else (0,1))
                        if all(hit(pts,ns,m) for m in product(*modes)):
                            tally[f"eliminated {da}{db}"] += 1
                            break
                    else:
                        survivors.append((r,h,pts,ns))
                        tally["unresolved"] += 1
    print(r, dict(tally))
print("Unresolved profiles (first 25):", survivors[:25])
```
