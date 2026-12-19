```python
from itertools import combinations
from functools import lru_cache

N = 57
def mask(indices):
    return sum(1 << i for i in indices)

def bits(m):
    return tuple(i for i in range(N) if (m >> i) & 1)

# Maximal window lengths for each bound, using Q(n) through n=52.
bounds = [(4,3), (7,4), (12,5), (15,6), (22,7), (26,8),
          (35,9), (40,10), (51,11), (52,12)]

def windows(n):
    out = set()
    for length, cap in bounds:
        for d in range(1, (n-1)//cap + 1):
            for start in range(n-cap*d):
                w = mask(range(start, min(n, start+length*d), d))
                out.add((w, cap))
    return sorted(out, key=lambda x: (x[1], x[0]))

W = windows(N)

@lru_cache(None)
def compressed(n):
    ws = windows(n)
    return [s for s in combinations(range(n), 5)
            if all((mask(s) & w).bit_count() <= c for w,c in ws)]

def copies(shape, dilate):
    span = shape[-1]
    for h in range(1, ((N-1)//span if dilate else 1)+1):
        for pat in {shape, tuple(span-i for i in reversed(shape))}:
            for j in range(N-h*span):
                yield mask(j+h*i for i in pat)

affine = set(copies((0,3,8,14,19,22), True))
# The five-in-19 extension obstruction is for a 57-term window;
# do not apply it at stride 5 merely because a compressed block has this shape.
five = set(copies((0,1,3,7,8), False))
exceptions = {(8,26,28,30), (14,38,40,52), (19,33,37,39)}

def run(t):
    F = mask((t,t+25,t+50))
    u = tuple(range((t-1)%5, N, 5))
    v = tuple(range((t+1)%5, N, 5))
    U,V = mask(u),mask(v)
    A = [mask(u[k] for k in s) for s in compressed(len(u))]
    B = [mask(v[k] for k in s) for s in compressed(len(v))]
    all_b = (1 << len(B))-1
    rows = [all_b for _ in A]
    def count():
        return sum(r.bit_count() for r in rows)

    @lru_cache(None)
    def atleast(w,k):
        if k <= 0:
            return all_b
        if k > min(5,w.bit_count()):
            return 0
        return sum(1 << j for j,b in enumerate(B) if (w&b).bit_count() >= k)

    @lru_cache(None)
    def a_counts(w):
        return tuple((a&w).bit_count() for a in A)

    for w,c in W:
        k = c+1-(F&w).bit_count()
        x,y = U&w,V&w
        if min(5,x.bit_count())+min(5,y.bit_count()) < k:
            continue
        bad = [atleast(y,k-i) for i in range(6)]
        for i,h in enumerate(a_counts(x)):
            rows[i] &= ~bad[h]
    stages = [len(A)*len(B), count()]

    @lru_cache(None)
    def containing_a(x):
        return tuple(i for i,a in enumerate(A) if a&x == x)

    def forbid(m):
        if m & ~(F|U|V):
            return
        x,y = m&U,m&V
        if x.bit_count()>5 or y.bit_count()>5:
            return
        bad = atleast(y,y.bit_count())
        if bad:
            keep = ~bad
            for i in containing_a(x):
                rows[i] &= keep

    for patterns in (affine,five):
        for m in patterns:
            forbid(m)
        stages.append(count())

    support = bits(F|U|V)
    pairs = {}
    for i,j in combinations(support,2):
        pairs.setdefault(i+j,[]).append((j-i,(1<<i)|(1<<j)))
    for group in pairs.values():
        for quad in combinations(group,4):
            if tuple(sorted(d for d,_ in quad)) not in exceptions:
                forbid(sum(m for _,m in quad))
    stages.append(count())

    result = []
    for a,r in zip(A,rows):
        while r:
            bit = r & -r
            result.append(F|a|B[bit.bit_length()-1])
            r -= bit
    assert len(result)==stages[-1]
    from math import comb
    print(t, (len(u),len(v)), comb(len(u),5)*comb(len(v),5),
          (len(A),len(B)), stages, "first", bits(result[0]) if result else None,
          flush=True)
    return result

print("t, class lengths, raw joins, compressed survivors per class, "
      "[compressed joins, all short windows, affine sextet, five-block, equal sums], first")
survivors = [run(t) for t in range(7)]
assert [len(r) for r in survivors] == [len(r) for r in reversed(survivors)]
print("total surviving masks:", sum(map(len,survivors)))
import numpy as np
np.savez_compressed("n57_mod5_join_survivors.npz",
                    **{f"t{t}": np.array(r,dtype=np.uint64) for t,r in enumerate(survivors)})
```
