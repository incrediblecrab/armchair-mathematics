```python
from collections import Counter
from itertools import product
from math import comb
import sympy as s

# Even n: write C_t=binom(n,t), V_t=(n-2t)^2 C_t, C_{-1}=V_{-1}=0.
# The slope of each increment (C_t-C_{t-1}, V_t-V_{t-1}) is T_t.
n, t = s.symbols("n t", integer=True)
z = n-2*t
T = s.factor(((n-t+1)*z**2-t*(z+2)**2)/(n-2*t+1))
assert s.expand(T-((z+1)**2-2*n-1)) == 0
assert s.expand(T-T.subs(t,t+1)-4*z) == 0
print("Even-n increment slope:", T, "; T_t - T_{t+1} =", 4*z)

# Summation by parts expresses both required moments using the same signed
# weights: (C_t-C_{t-1}) times the suffix sum of the offset signs.
# Translations and gaps only repeat suffix sums. If the nonzero suffix
# sums have one sign, moment 0 cannot vanish. If they change sign just
# once, even if moment 0 vanishes the two groups have strictly separated
# weighted means of T_t, so moment 2 cannot vanish.
def changes(signs):
    v, last, count = 0, 0, 0
    for d in reversed(signs):
        v += d
        curr = (v>0)-(v<0)
        if curr:
            count += int(last != 0 and curr != last)
            last = curr
    return count

for m in range(3,6):
    hist = Counter(changes(seq) for seq in product((1,-1), repeat=m)
                   if seq[0] == 1)
    print("offset count",m,"suffix sign changes over all sign patterns",dict(hist))
    if m <= 4:
        assert max(hist) <= 1

counts = Counter()
for w in range(2,13):
    for mask in range(1,1<<(w-1)):
        A = (0, *(i for i in range(1,w) if mask>>(i-1)&1), w)
        counts[changes([(-1)**i for i in A])] += 1
assert sum(counts.values()) == 4083
print("4083 masks through width 12 by suffix sign changes", dict(sorted(counts.items())))

# Odd n, A=(0,1,b,b+1) with odd b>=3: the two increments of
# (C_j z_j,C_j z_j^3) would have to be equal, not opposite.
# Put u=z_j-1, X=u^2, m=n+1. Their first coordinates have the
# signs of X-m, and their slopes are strictly ordered on each side of m.
u, X, Y = s.symbols("u X Y")
m = n+1
def increment(r):
    return s.expand(((m+u)*(u-1)**r-(m-u)*(u+1)**r)/2)
assert s.expand(increment(1)-(u**2-m)) == 0
assert s.expand(increment(3)-(u**4-3*n*u**2-m)) == 0
def slope(X):
    return (X**2-3*n*X-m)/(X-m)
diff = s.factor((slope(X)-slope(Y))/(X-Y))
assert s.cancel(diff-1-2*n*m/((X-m)*(Y-m))) == 0
print("Odd-n doublet secant slope difference divided by X-Y:", diff)
print("Same-sign first increments force unequal slopes; two zero first increments",
      "would force X=Y despite distinct positions strictly left of center.")

# Does a nonconstant member actually attain deficit 3 within the tested
# width bound? Give its certificate directly from the four windows
# and independently determine the degree by Newton differences.
N, k, A = 15, 0, (0,1,2,3,4,7)
support = sorted({v for i in A for v in (k+i,N-k-i)})
assert len(support) < N+1 and 2*(k+A[-1]) < N
F = [int(j in support) for j in range(N+1)]
S = tuple(sum((-1)**j*comb(N-3,j)*F[h+j] for j in range(N-2)) for h in range(4))
diffs, row = [], F
while row:
    diffs.append(row[0])
    row = [y-x for x,y in zip(row,row[1:])]
degree = max(i for i,c in enumerate(diffs) if c)
print("SHARPNESS CERTIFICATE n",N,"k",k,"A",A,"support",support,
      "windows",S,"Newton differences of orders 12..15",diffs[12:],
      "degree",degree,"deficit",N-degree)
assert S == (22,22,22,22) and degree == 12
```
