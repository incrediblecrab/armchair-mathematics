```python
from itertools import combinations

# Independently check the local certificate, retaining even components
# instead of assuming that they have already been merged into odd ones.
def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

shapes = set()
common_min = {}
for u in range(5):
    n = 10-u
    for blocks in partitions(n):
        odd = [i for i,s in enumerate(blocks) if s % 2]
        if len(odd) != u+2:
            continue
        for i,j in combinations(odd,2):
            # Each vertex sees every other block in H, except for xy.
            if any(n-s-int(s == 1 and k in (i,j)) > 7
                   for k,s in enumerate(blocks)):
                continue
            other = [s for k,s in enumerate(blocks) if k not in (i,j)]
            if u == 0:
                shapes.add(tuple(sorted((blocks[i]+sum(other), blocks[j]))))
            else:
                c = sum(other)
                assert c >= 3 or sorted(other) == [1,1]
                common_min[u] = min(common_min.get(u,26),c)
assert shapes == {(3,7),(5,5)}
print("Root types including even components:", sorted(shapes), common_min)

# Every vertex needs an empty-barrier hole. Here t=e(H[N(v)]) and b
# counts distinct nonneighbors having a nonempty-barrier witness.
q = []
for d in range(8):
    bmax = max(b for b in range(26-d) for t in range(d*(d-1)//2+1)
               if 2*b <= 6*d-2*t and 3*b-5*t <= 6*d-2*t)
    q.append(25-d-bmax)
print("Local necessary quotas:", q)
assert min(q) >= 1

# In the planted 3x7, a supporter with c neighbors in the seven-shore
# supplies weight 1 for a 4x4 core or weight 2 for a 6x2 core.
def w(c):
    return 2 if c >= 6 else int(c >= 4)

# Seven-shore members already see 2 or 3 vertices in the three-shore.
def seven_shore_capacity(base):
    return max((7-base-c)*w(c) for c in range(min(6,7-base)+1))

extra = 2 + seven_shore_capacity(2) + 6*seven_shore_capacity(3)
assert extra == 3
for c in range(8):
    assert (7-c)*w(c)-4*int(c < 2) <= 2*(c-2)
bound37 = extra + 2*((49-20)-2*16)
print("3x7: universal upper bound on capacity minus demand:", bound37)
assert bound37 < 0

# No 3x7 remains. For v in H, D=N(v), O=V-(D+v), c=|N(y) & D|
# for y in O. A rectangle for vy consumes four supporter incidences.
# h=1 designates a rectangle; h=0 designates a nonempty barrier.
def outside(c):
    return 7-c if c >= 4 else 0

for c in range(8):
    for h in (0,1):
        if not h and c < 2:
            continue
        a = int(not h and c == 2)
        assert 4*(outside(c)-4*h) <= 7*c-16+2*a-11*int(c >= 5)

# Inside supporters contribute at most t in total by the handshake
# lemma. At most 5t vertices can use h=0 and c=2: each needs an edge
# pq in D, and p has at most five neighbors besides v,q.
for g in range(7):
    inside = 6-g if g >= 4 else 0
    assert 2*inside <= g

# Sum the local inequalities. Sum(c) <= 6d-2t. Inside support contributes
# <=4t after scaling, and codegree-two exceptions <=10t, cancelling -14t.
# At an unpunctured vertex of a planted 5x5 at least one y has c>=5:
# three unpunctured shore-mates share the five neighbors, at most two
# are adjacent to v. Thus at least one 11-unit penalty is compulsory.
for d in range(5,8):
    m = 25-d
    bounds = [4*t + 7*(6*d-2*t) - 16*m + 2*(5*t) - 11
              for t in range(d*(d-1)//2+1)]
    assert max(bounds) < 0
    print(f"5x5 d={d}: universal upper bound on 4*(capacity-demand):",
          max(bounds))
```
