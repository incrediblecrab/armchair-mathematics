```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
import shutil
import importlib.util

print("native compiler:", shutil.which("g++") or shutil.which("clang++"),
      "numba:", importlib.util.find_spec("numba") is not None, flush=True)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rots(x, m):
    return tuple(((x << i) | (x >> (m-i))) & ((1 << m)-1) for i in range(m))

def mul(x, a, m):
    return sum(1 << (i*a % m) for i in bits(x))

# A coordinate up-compression preserves the agreement condition. In the only
# problematic pair a moved 0 and a stationary 0 cease to agree; the stationary
# word had its 1-mate in the old family, giving a witness avoiding that bit.
# In an upset, moving all common zeros of the first word to ones leaves exactly
# the common ones as agreements. Thus the intersection graph below computes
# the agreement clique number as well, including the self-intersection test.
def clique_intersection(m, witnesses):
    n = 1 << m
    eligible = [any(s & w == w for w in witnesses) for s in range(n)]
    words = [x for x in range(n) if eligible[x]]
    words.sort(key=lambda x: (-sum(eligible[x & y] for y in words0), x)) if False else None
    deg = {x: sum(eligible[x & y] for y in words) for x in words}
    words.sort(key=lambda x: (-deg[x], x))
    adj = [sum(1 << j for j,y in enumerate(words) if x != y and eligible[x & y])
           for x in words]
    star = witnesses[0]
    best = [x for x in words if x & star == star]
    def search(P, stack):
        nonlocal best
        if not P:
            if len(stack) > len(best):
                best = [words[i] for i in stack]
            return
        order, bound, c = [], [], 0
        left = P
        while left:
            c += 1
            q = left
            while q:
                bit = q & -q
                i = bit.bit_length() - 1
                left ^= bit
                q &= ~bit & ~adj[i]
                order.append(i)
                bound.append(c)
        while order:
            i = order.pop()
            if len(stack) + bound.pop() <= len(best):
                return
            search(P & adj[i], stack + [i])
            P ^= 1 << i
    search((1 << len(words))-1, [])
    assert all(eligible[x & y] for x in best for y in best)
    return len(best), best

for m in (5, 7):
    N = 1 << m
    reps = sorted({min(rots(x,m)) for x in range(N)})
    for k in range(m+1):
        R = [r for r in reps if r.bit_count() == k]
        action = [[R.index(min(rots(mul(r,a,m),m))) for r in R] for a in range(1,m)]
        vals = {}
        for mask in range(1,1 << len(R)):
            orbit = {sum(1 << perm[i] for i in bits(mask)) for perm in action}
            if min(orbit) != mask:
                continue
            witnesses = sorted({w for i in bits(mask) for w in rots(R[i],m)})
            if k == 1:  # complementary words cannot coexist; a star attains half
                omega = N // 2
            else:
                omega, _ = clique_intersection(m,witnesses)
            for x in orbit:
                vals[x] = omega
        target = 1 << (m-k)
        assert all(v >= target for v in vals.values())
        assert all(vals[1 << i] == target for i in range(len(R)))
        good = [mask for mask,v in vals.items() if v == target]
        maxgood = sorted(mask for mask in good
                         if not any(mask != t and mask & t == mask for t in good))
        print("m,k", m,k, "rotation reps", R, "maximal tight type masks", maxgood,
              "omega histogram", sorted(Counter(vals.values()).items()), flush=True)
```
