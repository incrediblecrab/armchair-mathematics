```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import json, tempfile, pathlib, shutil

# Interface = nonisolated part of D[X,Y], with tail and head colors distinguished.
# a=|X| <= b=|Y| by reversal; z=12-a-b. h>=q+max(a,b)+4*z
# by summing degrees on the heavy side, while h<=11+z by the forest bound.
# Deleting Z and a vertex cover of the interface gives matching number >=3-z.
def partitions(n):
    if n == 0:
        yield ()
    else:
        for p in partitions(n-1):
            for i in range(max(p, default=-1)+2):
                yield p+(i,)

@lru_cache(None)
def canon(rows):
    c = max(rows, default=0).bit_length()
    return min(tuple(sorted(sum(1 << perm[j] for j in range(c) if row >> j & 1)
                            for row in rows)) for perm in permutations(range(c)))

@lru_cache(None)
def matching(rows, used=0):
    if not rows:
        return 0
    m = matching(rows[1:], used)
    bits = rows[0] & ~used
    while bits:
        bit = bits & -bits
        m = max(m, 1 + matching(rows[1:], used | bit))
        bits ^= bit
    return m

@lru_cache(None)
def shapes(q):
    ans = set()
    for left, right in product(partitions(q), repeat=2):
        if len(set(zip(left, right))) != q:
            continue
        if max(Counter(left).values(), default=0)>3 or max(Counter(right).values(), default=0)>3:
            continue
        rows = [0]*(1+max(left, default=-1))
        for i,j in zip(left,right):
            rows[i] |= 1<<j
        ans.add(canon(tuple(sorted(rows))))
    return sorted(ans)

cases = []
for z in range(5):
    for a in range(4,(12-z)//2+1):
        b=12-z-a
        for q in range(max(0,3-z), a-2*z):
            for rows in shapes(q):
                c=max(rows,default=0).bit_length()
                if len(rows)<=a and c<=b and matching(rows)>=3-z:
                    cases.append((a,b,z,q,rows))

work=pathlib.Path(tempfile.mkdtemp(prefix="mader12-"))
(work/"shapes.json").write_text(json.dumps(cases))
print("workspace:",work)
print("rows are bitmasks on Y; append zero rows and columns up to a by b")
for i,(a,b,z,q,rows) in enumerate(cases,1):
    print(f"{i:02}  (a,b,z,q)={(a,b,z,q)}  rows={rows}  matching={matching(rows)}")
print("counts:", sorted(Counter((a,b,z,q) for a,b,z,q,_ in cases).items()), "total",len(cases))
print("proof checkers:",{x:shutil.which(x) for x in ("drat-trim","gratgen","lrat-check","cake_lpr")})
```
