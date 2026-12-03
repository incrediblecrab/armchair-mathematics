```python
from functools import reduce
from operator import or_, and_

# Evaluate each certificate on all 32,768 labeled normalized four-input gates
# simultaneously. Bit h represents truth table g=2*h (bit z is g(z)).
N = 1 << 15
U = (1 << N) - 1
col = [0] + [(U // ((1 << (1 << k)) + 1)) << (1 << k) for k in range(15)]
dirs = [1, 2, 4, 8]
edge = [{j: col[x] ^ col[x ^ j] for j in dirs} for x in range(16)]
def star_hits(y, z):
    return reduce(or_, (edge[y][j] for j in dirs if j & z), 0)

def cert(x, fixed=None):
    # With no fixed mask take D=star(x); otherwise require fixed D ⊆ star(x).
    active = {i: edge[x][i] if fixed is None else (U if fixed & i else 0) for i in dirs}
    ok = reduce(or_, active.values(), 0)
    for i in dirs:
        if active[i]:
            branch = edge[x][i]
            for z in range(1, 16):
                hits_D = reduce(or_, (active[j] for j in dirs if z & j), 0)
                branch &= (U ^ col[z]) | hits_D | star_hits(x ^ i, z)
            ok &= (U ^ active[i]) | branch
    return ok

pool = {(x, 0): cert(x) for x in range(16)}  # mask 0 denotes the dynamic star
target = U ^ 1
full = reduce(or_, pool.values(), 0)
miss = target & ~full
print("labeled nonconstant gates lacking a full-star two-step certificate:", miss.bit_count())
for x in range(16):
    for d in range(1,16):
        v = cert(x, d)
        if v & miss:
            pool[x,d] = v

# A short fixed menu simplifies the forthcoming kernel-checked truth-table lemma.
remaining = target
menu = []
while remaining:
    k = max(pool, key=lambda k: (pool[k] & remaining).bit_count())
    assert pool[k] & remaining
    menu.append(k)
    remaining &= ~pool[k]
for k in menu[::-1]:
    if reduce(or_, (pool[l] for l in menu if l != k), 0) == target:
        menu.remove(k)
assert reduce(or_, (pool[k] for k in menu), 0) == target
print("menu (x,D; D=0 means star(x)):", menu)
```
