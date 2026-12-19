```python
from itertools import combinations
from collections import Counter
from math import comb, prod
from functools import reduce
from operator import xor

# Nonzero dual vectors label point centers in the F_2 realization.
U = (1, 2, 4, 8, 16, 31)
def table(cols):
    out = [0]
    for c in cols:
        out += [x ^ c for x in out]
    return out

frames = set()
for five in combinations(range(1, 32), 5):
    last = reduce(xor, five)
    if last > five[-1] and len(set(table(five))) == 32:
        frames.add(five + (last,))
assert len(frames) * 720 == prod(32 - 2**i for i in range(5))

gens = []
for j in range(5):
    p = list(U)
    p[j], p[j+1] = p[j+1], p[j]
    gens.append(table(p[:5]))

remaining = frames.copy()
reps = []
while remaining:
    f = min(remaining)
    remaining.remove(f)
    todo = [f]
    size = 0
    while todo:
        w = todo.pop()
        size += 1
        for t in gens:
            v = tuple(sorted(t[x] for x in w))
            if v in remaining:
                remaining.remove(v)
                todo.append(v)
    reps.append((f, size))
print("frames, double cosets, orbit sizes:", len(frames), len(reps),
      sorted(Counter(s for _, s in reps).items()))

def profile(f):
    b = [0]*32
    for h in f:
        b[h] = 2
    lines = set()
    for h, j in combinations(f, 2):
        assert b[h ^ j] == 0
        b[h ^ j] = 1
        lines.add(tuple(sorted((h, j, h ^ j))))
    return b, lines

b0, l0 = profile(U)
def arithmetic(f):
    b1, l1 = profile(f)
    lines = l0 | l1
    def calc(n, k):
        a = 3*(n+k)
        b = [n*x+k*y for x,y in zip(b0,b1)]
        V = a**4 - sum(x**4 for x in b)
        Q = comb(a-1,4) - sum(comb(x,4) for x in b)
        for l in lines:
            c = n*(l in l0) + k*(l in l1)
            s = sum(b[h] for h in l)-a
            # Strict transform of this line has normal bundle O(-2)^3:
            # its three F_2-points were blown up. Sum the exceptional
            # restriction Euler characteristics; V is 24 times the
            # degree-four homogeneous part of the same expression.
            Q += (1+s)*comb(c,3) - 6*comb(c+1,4)
            V += 4*s*c**3 - 6*c**4
        return V,Q
    return calc

ctrl = arithmetic(U)
print("single-frame controls (V,Q):", [ctrl(i,0) for i in range(1,5)])
assert ctrl(1,0)[0] == 0 and ctrl(2,0) == (0,-1)

def differences(q):
    out = []
    while q:
        out.append(q[0])
        q = [y-x for x,y in zip(q,q[1:])]
    return out

volumes = Counter()
discarded = []
summary = {k:Counter() for k in (1,2)}
tail_starts = Counter()
negative = []
smallest = {}
for f, size in reps:
    calc = arithmetic(f)
    V = calc(1,1)[0]
    volumes[V] += 1
    assert V >= 0
    if not V:
        discarded.append((f,size))
        continue
    for k in (1,2):
        d = differences([calc(n,k)[1] for n in range(1,6)])
        assert d.pop() == 0
        initial = tuple(d)
        n = 1
        best = (d[0], n)
        # If the highest nonzero forward difference is positive, all
        # lower differences eventually become nonnegative. From then
        # on the Newton expansion proves monotonicity for every n.
        lead = next((v for v in reversed(d[1:]) if v), 0)
        while min(d[1:]) < 0:
            if lead < 0 and d[0] < 0:
                break
            d = [x+y for x,y in zip(d,d[1:])] + [d[-1]]
            n += 1
            best = min(best,(d[0],n))
        tail_starts[k,n] += 1
        val,arg = best
        summary[k][val] += 1
        row = (val,arg,f,size,calc(arg,k)[0],initial)
        if k not in smallest or row < smallest[k]:
            smallest[k] = row
        if val < 0:
            assert calc(arg,k) == (row[4],val) and row[4] > 0
            negative.append((k,row))

print("zero-volume representatives:", discarded)
print("V(1,1) : orbit count:", sorted(volumes.items()))
for k in (1,2):
    print("k, integer-minimum histogram, least row:", k,
          sorted(summary[k].items()), smallest.get(k))
print("k and start of monotone tail (or negative witness):", sorted(tail_starts.items()))
print("negative orbit/slice count and first witnesses:", len(negative), negative[:12])
```
