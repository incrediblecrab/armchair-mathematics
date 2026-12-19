```python
from collections import Counter, defaultdict
from itertools import product

n, N, p = 8196, 8193, 4099
left = tuple(range(4086, 4096))
right = tuple(n-k for k in left)
assert sorted((*left, *right, *range(4096, 4101))) == list(range(4086, 4111))

def signed_binomial_row(m):
    row = [1]
    for k in range(m):
        a, rem = divmod(-row[-1]*(m-k), k+1)
        assert rem == 0
        row.append(a)
    return row

# The previous frontier forced zero through reflected depth 4085.
# Check the last prime directly against the exact, unfolded moment row.
b = signed_binomial_row(n)
assert b == b[::-1] and b[4098] % p == 0
assert all(b[k] % p == k+1 for k in range(4098))
weights = tuple(p-k-1 for k in left)
hist = Counter()
for h in product(range(3), repeat=len(left)):
    u = sum(a*v for a,v in zip(weights,h))
    hist[u] += 1
assert sum(hist.values()) == 3**10
assert max(hist) < p and hist[0] == 1
print("Last-prime certificate: -M0 mod 4099 is represented by sum(weights*H).")
print("Indices:", left, "weights:", weights, "range:", (min(hist),max(hist)),
      "ternary completions:", sum(hist.values()), "passing:", hist[0])

# Independently exhaust all 2^20 oriented completions using exact windows.
w = signed_binomial_row(N)
def subset_windows(indices):
    sums = [(0,0,0,0)]
    for k in indices:
        col = tuple(w[k-h] for h in range(4))
        sums += [tuple(x+y for x,y in zip(v,col)) for v in sums]
    return sums

L, R = subset_windows(left), subset_windows(right)
def count_matches(cols):
    rc = Counter(tuple(v[j] for j in cols) for v in R)
    return sum(rc[tuple(-v[j] for j in cols)] for v in L)

print("Oriented completions tested:", len(L)*len(R))
print("Passing each exact window separately:", [count_matches((j,)) for j in range(4)])
print("Passing the first 1,2,3,4 exact windows:", [count_matches(range(j)) for j in range(1,5)])
index = defaultdict(list)
for mask,v in enumerate(R):
    index[v].append(mask)
survivors = []
for m,v in enumerate(L):
    for r in index.get(tuple(-x for x in v), ()):
        support = sorted([k for i,k in enumerate(left) if m>>i&1] +
                         [k for i,k in enumerate(right) if r>>i&1])
        windows = tuple(sum(w[k-h] for k in support) for h in range(4))
        survivors.append((support,windows))
print("All normalized survivors (full support, exact S_0,...,S_3):", survivors)
assert survivors == [([], (0,0,0,0))]
print("Complement windows:", (sum(w),)*4)
```
