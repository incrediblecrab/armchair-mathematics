```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import factorial, prod

def parts(n, bound=None):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, n if bound is None else bound), 0, -1):
            for tail in parts(n-i, i):
                yield (i,) + tail

def content(lam):
    return sum(a*(a-1)//2-i*a for i,a in enumerate(lam))

@lru_cache(None)
def char(lam, mu):
    if not mu:
        return int(not lam)
    # A rim-hook removal is a bead move down by mu[0] in beta numbers.
    beta = [a+len(lam)-i-1 for i,a in enumerate(lam)]
    ans = 0
    for i,b in enumerate(beta):
        c = b-mu[0]
        if c < 0 or c in beta:
            continue
        v = sorted(beta[:i]+beta[i+1:]+[c], reverse=True)
        nu = tuple(x for j,t in enumerate(v) if (x:=t-len(v)+j+1)>0)
        ans += (-1)**sum(c<t<b for t in beta)*char(nu,mu[1:])
    return ans

types = Counter()
for a,b,c,d in permutations(range(1,16),4):
    if c == a^b or d in (a^b,a^c,b^c,a^b^c):
        continue
    L = [0,a,b,a^b,c,c^a,c^b,c^a^b]
    L += [x^d for x in L]
    for h in range(16):
        seen = 0
        cycles = []
        for i in range(16):
            if seen >> i & 1:
                continue
            j,k = i,0
            while not (seen >> j & 1):
                seen |= 1<<j
                j,k = L[j]^h,k+1
            cycles.append(k)
        types[tuple(sorted(cycles,reverse=True))] += 1
gsize = sum(types.values())
assert gsize == 322560 and all(len(mu)%2==0 for mu in types)
P = list(parts(16))
Z = []
for lam in P:
    if content(lam) == 0:
        s = sum(n*char(lam,mu) for mu,n in types.items())
        assert s % gsize == 0
        print("zero-eigenvalue shape, affine fixed multiplicity:",lam,s//gsize)
        if s:
            Z.append(lam)

def dominates(lam,alpha):
    return all(sum(lam[:i])>=sum(alpha[:i]) for i in range(1,len(alpha)+1))
safe = [al for al in P if not any(dominates(lam,al) for lam in Z)]
# For a Young subgroup H of block sizes al on the left, its double-coset
# totals are forced to be orbit_size/120 whenever no surviving zero shape
# dominates al. Test prime-power stabilizers inside G: their point orbits
# must refine the blocks of H, and yield divisibility certificates.
@lru_cache(None)
def fits(items,bins):
    if not items:
        return True
    x,*rest = items
    for y in set(bins):
        if y>=x:
            v=list(bins)
            v.remove(y)
            if y>x: v.append(y-x)
            if fits(tuple(rest),tuple(sorted(v,reverse=True))):
                return True
    return False

print("affine cosets per parity, required cosets, invertible block shapes:",
      factorial(16)//(2*gsize),factorial(14)//gsize,len(safe))
hits=[]
for al in safe:
    B=prod(factorial(i) for i in al)
    for mu in types:
        from math import lcm
        order=lcm(*mu)
        if B%(240*order) and fits(mu,al):
            hits.append((al,mu,order,B))
print("cyclic stabilizer obstructions:",hits[:12],len(hits))
print("closest shapes (v2(|H|), allowed fixed subgroup 2-exponent):",
      [(al,(B & -B).bit_length()-1-4) for al in safe
       if (B:=prod(factorial(i) for i in al))%256])
```
