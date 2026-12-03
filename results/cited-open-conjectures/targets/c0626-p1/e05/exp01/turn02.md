```python
from itertools import permutations
from collections import Counter

# Expand the tagged representatives back into sorted systematic matrices,
# without identifying different row orders that happen to give equivalent codes.
base = [
    ([1458,486,162,162,162,121], [0]*5+[1]),
    ([1458,486,486,486,486,121], [0]*5+[1]),
    ([1458,486,486,486,1458,1458], [0]*6),
    ([1458,486,486,486,1458,1822], [0]*5+[1]),
    ([1458,486,121,121,121,121], [0,0,1,1,1,1]),
    ([1458]*6, [0]*6),
    ([1458]*5+[1822], [0]*5+[1]),
    ([1458]*3+[2186]*3, [0]*3+[1]*3),
    ([1458]*2+[1822]*4, [0]*2+[1]*4),
    ([2025,1971,1953,1947,1945,972], [0]*5+[1]),
    ([972,810,756,738,732,730], [1]*6),
    ([2186]*6, [1]*6),
]
digits = lambda i: tuple((i//3**j)%3 for j in range(7))
rules = {
    "row,tag": lambda r,t: (r,t),
    "tag,row": lambda r,t: (t,r),
    "row-reversed,tag": lambda r,t: (r[::-1],t),
    "tag,row-reversed": lambda r,t: (t,r[::-1]),
    "type,row,tag": lambda r,t: (r.count(1),r.count(2),r,t),
    "type,tag,row": lambda r,t: (r.count(1),r.count(2),t,r),
    "type,tag,row-reversed": lambda r,t: (r.count(1),r.count(2),t,r[::-1]),
}
counts = {name: [] for name in rules}
for ids, tags in base:
    for sign in ([1,2] if any(tags) else [1]):
        start = tuple((digits(i), sign*t) for i,t in zip(ids,tags))
        forms = set()
        for perm in set(permutations(start)):
            rr, tt = zip(*perm)
            cols = sorted(zip(*rr))
            forms.add(tuple(zip(zip(*cols),tt)))
        for name, key in rules.items():
            n = sum(all(key(*x) <= key(*y) for x,y in zip(form,form[1:]))
                    for form in forms)
            assert n
            counts[name].append(n)
for name, cc in counts.items():
    print(name, "sorted forms", sum(cc), "forms per tagged orbit", sorted(Counter(cc).items()))
    if sum(cc) == 30:
        print("multiplicities in input order:", cc)
```
