```python
from functools import lru_cache
from itertools import combinations
from collections import Counter

m, h, n = 13, 3, 39
B = [(0,0),(0,1),(1,0),(3,1),(9,2)]
def bit(x,y):
    return 1 << (x % m + m*(y % h))

T = [sum(bit(x+a,y+b) for a,b in B) for y in range(h) for x in range(m)]
assert max((s&t).bit_count() for s,t in combinations(T,2)) == 1
full = (1<<n)-1

def exact_signature(I):
    I = frozenset(I)
    fixed = 0
    for i in I:
        fixed |= T[i]
    edges = tuple(sorted({t & ~fixed for i,t in enumerate(T) if i not in I}))

    @lru_cache(maxsize=16384)
    def count(free, E):
        if not E:
            return 1 << free.bit_count()
        if E[0] == 0:
            return 0
        singles = 0
        for e in E:
            if e & (e-1) == 0:
                singles |= e
        if singles:
            return count(free & ~singles, tuple(e for e in E if not (e & singles)))
        score = Counter()
        for e in E:
            a = e
            while a:
                b = a & -a
                a ^= b
                score[b] += 1 << (5-e.bit_count())
        b = max(score,key=score.get)
        return (count(free ^ b, tuple(e for e in E if not (e & b))) +
                count(free ^ b, tuple(sorted({e & ~b for e in E}))))
    ans = count(full ^ fixed, edges)
    count.cache_clear()
    return ans

pure = exact_signature([0,m,2*m])
two = 3*exact_signature([0,m])
mixed = {(d,j):3*exact_signature([0,m,d+m*j]) for d in range(1,m) for j in range(h)}
print("n=39 anchored-column sizes: exactly two",two,"pure triple",pure,
      "mixed triple orbit weights",sorted(Counter(mixed.values()).items()),flush=True)
assert m*two == 7311068193
assert m*(pure+sum(mixed.values())) == 9390695782

# A mixed triple has a double column x and singleton column y.
# Distinct column supports can be compatible only if they share their
# double column. If two double columns occur, all supports are the same.
# In this branch no x has three selected mixed orbits; at most one pure
# triple is possible. Enumerate even the pair constraints on a common support.
def vrot(s):
    return ((s<<m)&full) | (s>>(2*m))

def compatible(a,b):
    return all(a & c for c in (b,vrot(b),vrot(vrot(b))))

one_double = pure + sum(sorted(mixed.values(),reverse=True)[:2])
two_doubles = 0
for y in range(1,m):
    types = []
    for x,z in [(0,y),(y,0)]:
        for j in range(h):
            R = bit(x,0)|bit(x,1)|bit(z,j)
            types.append((R,mixed[((z-x)%m,j)],x))
    for k in range(2,5):
        for C in combinations(types,k):
            cnt = Counter(x for _,_,x in C)
            if len(cnt)!=2 or max(cnt.values())>2:
                continue
            if all(compatible(p[0],q[0]) for p,q in combinations(C,2)):
                two_doubles = max(two_doubles,pure+sum(w for _,w,_ in C))
upper_ge4 = 2705442758   # exact horizontal-clique bound from turn 3
small = upper_ge4 + max(one_double,two_doubles)
print("at most two mixed orbits per double column: r=3 layer bounds",
      one_double,two_doubles,"all-layer upper",small,flush=True)

# With three selected mixed orbits sharing x, a set with exactly one
# witness phase at x must supply a particular outsider witness for each
# mixed orbit (the unique unhit rotation). These witnesses are distinct.
# With zero phases it must supply all three phases at an outsider column.
# Certify the smallest possible union for the forced outsider witnesses.
outs = [T[i] for i in range(n) if i%m]
u3 = min((a|b|c).bit_count() for a,b,c in combinations(outs,3))
u0 = min((T[d]|T[d+m]|T[d+2*m]).bit_count() for d in range(1,m))
extra = 3*(1 << (n-u3)) + (1 << (n-u0))
majority = 2952790016
large = majority-two+extra
print("three mixed orbits at x: required union sizes",u3,u0,
      "nonmajority upper",extra,"all-layer upper without r=2",large,flush=True)
print("without r=2: upper",max(small,large),"majority attained",majority,
      "exact optimum certified?",max(small,large)<=majority,flush=True)
```
