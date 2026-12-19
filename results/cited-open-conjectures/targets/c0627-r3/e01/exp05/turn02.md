```python
import itertools as it
import numpy as np

# Test all larger dyadic q at once by restricting to selections x=(q/4)*z.
# For q>=8 these counts are even, so every half-shift disappears. What
# remains is a length-20 table z with row and column sums divisible by 4.
# If m_ij<q then h=floor(m/(q/4)) has entries in {0,1,2,3}.
rows = [r for r in it.product(range(4), repeat=4) if sum(r) % 4 == 0]
shape = (4,)*12
good = np.zeros(shape, dtype=np.bool_)
nw = 0
for a, b in it.product(rows, repeat=2):
    c = tuple((-x-y) % 4 for x,y in zip(a,b))
    if sum(a)+sum(b)+sum(c) == 20:
        good[a+b+c] = True
        nw += 1
# Exact upward closure: good[h] iff some witness z satisfies z<=h.
for axis in range(12):
    np.logical_or.accumulate(good, axis=axis, out=good)

s6 = np.array([sum(a) for a in it.product(range(4), repeat=6)])
flat = good.reshape(4096,4096)
bad_hist = np.zeros(37, dtype=np.int64)
all_hist = np.zeros(37, dtype=np.int64)
base = np.bincount(s6, minlength=19)
for i,s in enumerate(s6):
    bad_hist[s:s+19] += np.bincount(s6[~flat[i]], minlength=19)
    all_hist[s:s+19] += base
assert sum(all_hist) == 4**12
mx = int(np.flatnonzero(bad_hist)[-1])
print("exact distinct witness count tables at coarse exponent 4:", nw)
print("maximum sum(h) with no witness:", mx)
print("sum(h), losing, total:", [(s,int(bad_hist[s]),int(all_hist[s]))
                                   for s in range(min(28,mx),37)])
for i,s in enumerate(s6):
    j = np.flatnonzero((~flat[i]) & (s6+s==mx))
    if j.size:
        print("example maximum losing cap table:",
              np.array(np.unravel_index(i*4096+int(j[0]), shape)).reshape(3,4).tolist())
        break

# Sum(m)=10q-5 implies sum(h)>=ceil((10q-5-12*(q/4-1))/(q/4)).
# The weakest bound over all dyadic q>=8 is 29.
for q in (8,16,32,64,128):
    d = q//4
    lb = (10*q-5-12*(d-1)+d-1)//d
    print("q",q,"guaranteed coarse capacity",lb,"all m_ij<q and all shifts excluded:",lb>mx)
print("all dyadic q>=8 excluded with m_ij<q:", mx<29)
```
