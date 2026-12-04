```python
from collections import defaultdict
from itertools import product
from sympy import primerange

N = 8223
m = N // 2 + 1
T = (-1, 0, 1)

def signed_row(n, length):
    v = [1]
    for i in range(1, length):
        v.append(-v[-1] * (n + 1 - i) // i)
    return v

B = signed_row(N, m)
H = [0] + [-x for x in signed_row(N - 2, m - 1)]
assert all(x % 4111 == 4110 for x in H[1:])
fixed = set(range(26)) | set(range(4099, m))
seen = set()
states = [{}]

for p in (8191, 4093, 8179):
    row = {i: (B[i] % p, H[i] % p) for i in range(m)
           if i not in fixed and (B[i] % p or H[i] % p)}
    new = sorted(row.keys() - seen)
    left, right = new[:len(new)//2], new[len(new)//2:]
    def words(indices):
        for v in product(T, repeat=len(indices)):
            yield (sum(row[i][0]*x for i,x in zip(indices,v)) % p,
                   sum(row[i][1]*x for i,x in zip(indices,v)) % p, v)
    lookup = defaultdict(list)
    for b,h,v in words(left):
        lookup[b,h].append(v)
    rw = list(words(right))
    out = []
    for s in states:
        b0 = sum(b*s.get(i,0) for i,(b,h) in row.items())
        h0 = sum(h*s.get(i,0) for i,(b,h) in row.items())
        for b,h,v in rw:
            for u in lookup.get(((-b0-b) % p, (-h0-h) % p), ()):
                out.append({**s, **dict(zip(new, u+v))})
    seen.update(new)
    states = out
    print("prime", p, "new", new, "words per input", 3**len(new),
          "output states", len(states), "all-zero on",
          sorted(i for i in seen if all(s[i] == 0 for s in states)))
    if len(states) <= 15:
        print("nonzero entries of states:", [[(i,s[i]) for i in sorted(s) if s[i]] for s in states])

free = set(range(m)) - fixed - seen
print("unassigned:", len(free), "sum constraint feasible states:",
      sum(abs(sum(s.values())) <= len(free) for s in states))
choices = []
for p in primerange(3, N+1):
    active = [i for i in free if B[i] % p or H[i] % p]
    if active:
        choices.append((len(active), int(p), active[:5], active[-5:]))
print("next smallest joins:", sorted(choices)[:14])
```
