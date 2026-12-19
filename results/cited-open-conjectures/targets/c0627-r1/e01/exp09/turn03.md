```python
from itertools import product
from collections import Counter
from math import comb

u = (1,)*5
p = [u] + [tuple(int(h in (i, (i+1)%5)) for h in range(5)) for i in range(5)]
G = [g for v in p for g in (v, tuple(1-y for y in v))] + [(1,0,0,0,0)]
A = {1,3,5}
W = [tuple(2*y-1 for y in v) for v in p]
assert all(sum(w[h] for w in W) == 0 for h in range(5))
assert all(sum(W[i][h] for i in A) == 2*G[-1][h]-1 for h in range(5))

# In a sum-30 box the low pair has caps a,b and the singleton has cap c,
# all <= Q-1 for Q=q/4. The ten high caps have total deficit H=a+b+c-5
# from q-1. Try differences d_i=(t-s*1_A)*x except for one wrap by +/-q.
def templates(low):
    for mode, s, t in ((0,0,1), (1,0,-1), (2,1,int(low in A))):
        v = tuple(t-s*(i in A) for i in range(6))
        for j in range(6):
            if j != low and v[j]:
                yield mode, s, v, j, 2*j+int(v[j]>0)

slopes = set()
for low in range(6):
    ts = list(templates(low))
    assert Counter(row[0] for row in ts) == {0:5,1:5,2:3}
    assert len({row[-1] for row in ts if row[0] < 2}) == 10
    assert len({row[-1] for row in ts if row[0] == 2}) == 3
    for mode,s,v,j,idx in ts:
        # Minimum length = q + l*x. Sum |d| on high pairs = q + h*x.
        l = s+sum(map(abs,v))-2
        h = sum(abs(y) for i,y in enumerate(v) if i!=low)-2
        slopes.add((l,h))
        assert not l%2
print("one-wrap templates:", sum(len(list(templates(i))) for i in range(6)),
      "exact (min-length slope, high absolute-difference slope):", sorted(slopes))

# If no wrap cap is large enough, H >= 5(a+b) and H >= 3c.
# Check the coefficient certificate after substituting H=a+b+c-5.
import sympy as sy
a,b,c,Q = sy.symbols("a b c Q", integer=True)
H = a+b+c-5
print("3*(H-5(a+b))+5*(H-3c)+7H =", sy.expand(3*(H-5*(a+b))+5*(H-3*c)+7*H))
# High caps individually >= q-1-H, H <= 3Q-8. Full high pairs can
# accommodate 10(q-1)-sum_high |d| terms; deficits lose at most 2H.
q = 4*Q
print("min high cap minus (Q-1), lower bound:", sy.expand(q-1-(3*Q-8)-(Q-1)))
print("target minus minimum length, lower bound:", sy.expand(5*q-(q+4*(Q-1))))
print("maximum high length minus target, lower bound:",
      sy.expand(10*(q-1)-(q+3*(Q-1))-2*(3*Q-8)-5*q))

def witness(q,m,low):
    for mode,s,v,j,idx in templates(low):
        x = (m[2*low],m[2*low+1],m[12])[mode]
        if m[idx] < q-x:
            continue
        d = [z*x for z in v]
        d[j] -= v[j]*q
        n = [z for y in d for z in (max(0,y),max(0,-y))]+[s*x]
        assert all(z <= cap for z,cap in zip(n,m))
        rem = 5*q-sum(n)
        assert rem >= 0 and not rem%2
        for i in range(6):
            f = min(rem//2,m[2*i]-n[2*i],m[2*i+1]-n[2*i+1])
            n[2*i] += f
            n[2*i+1] += f
            rem -= 2*f
        assert rem == 0 and sum(n) == 5*q
        assert all(sum(z*g[h] for z,g in zip(n,G))%q==0 for h in range(5))
        return mode,tuple(n)
    raise AssertionError(("uncovered",q,m))

def comps(n,r):
    if r == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,r-1):
                yield (i,)+tail

counts = Counter()
for low in range(6):
    for a,b,c in product(range(1,4), repeat=3):
        H = a+b+c-5
        if H < 0:
            continue
        for deficits in comps(H,10):
            it = iter(deficits)
            m = [z for j in range(6) for z in
                 ((a,b) if j==low else (15-next(it),15-next(it)))]+[c]
            assert sum(m)==155
            counts[witness(16,m,low)[0]] += 1
print("q=16: all residual cap vectors certified, by mode:", dict(counts))
for Q in (2,4,8,16):
    total = 6*sum(comb(a+b+c+4,9) for a,b,c in product(range(1,Q), repeat=3)
                  if a+b+c>=5)
    print("q",4*Q,"caps in sum-30 boxes at target:",total)
m = [1,1]+[62]*10+[13]
print("q=64 cap example forcing singleton mode:", m, "mode and witness:", witness(64,m,0))
```
