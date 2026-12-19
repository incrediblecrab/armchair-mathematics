```python
from collections import Counter
from itertools import product

def shifts(rows):
    for j in range(11):
        for r in range(3):
            yield { (i+j) % 11: ((m << r) | (m >> (3-r))) & 7
                    for i, m in rows.items() }

def even_words(host):
    choices = [[m << (3*j) for m in (0, 3, 5, 6) if m & allowed == m]
               for j, allowed in host.items()]
    return {sum(parts) for parts in product(*choices)}

def translate(x, j, r):
    y = 0
    for i in range(11):
        m = (x >> (3*i)) & 7
        y |= (((m << r) | (m >> (3-r))) & 7) << (3*((i+j) % 11))
    return y

def span(labels):
    s = {0}
    for v in labels:
        s |= {x ^ v for x in s}
    return s

# Certify the two bounds on the number of column-parity vectors
# without relying on a previously reported order-11 result.
def parity_labels(cols):
    k = len(cols)
    hosts = [tuple((i+j) % 11 for i in cols) for j in range(11)]
    labels = {i: 1 << b for b, i in enumerate(cols)}
    def solve():
        if len(labels) == 11:
            return tuple(labels[i] for i in range(11))
        options = []
        for i in range(11):
            if i in labels:
                continue
            banned = set()
            for h in hosts:
                if i in h:
                    banned |= span(labels[t] for t in h if t in labels)
            options.append((sorted(set(range(1, 1 << k)) - banned), i))
        vals, i = min(options, key=lambda a: (len(a[0]), a[1]))
        for v in vals:
            labels[i] = v
            ans = solve()
            if ans is not None:
                return ans
            del labels[i]
        return None
    ans = solve()
    assert ans and all(len(span(ans[i] for i in h)) == 1 << k for h in hosts)
    return ans

for cols in ((0,1,2,3,4), (0,1,3,5)):
    print("parity support, labels:", cols, parity_labels(cols), flush=True)

w = [0]*11
for i, v in enumerate((1,2,4,1,2,4,3,6,7,5,6)):
    w[2*i % 11] = v
def four_label(x):
    y = 0
    for j in range(11):
        m = (x >> (3*j)) & 7
        if m in (3,5):
            y ^= w[j]
        if m in (6,5):
            y ^= w[j] << 3
    return y

four = [even_words(h) for h in shifts({0:6, 1:7, 3:7, 5:5})]
images = Counter(len({four_label(x) for x in h}) for h in four)
assert images == {64:33}
print("four-column kernel image sizes:", dict(images), flush=True)

five = [even_words(h) for h in shifts({0:7, 1:3, 2:6, 3:3, 4:1})]
assert len(five) == 33 and all(len(h) == 32 for h in five)
K = set.union(*five)
todo = K - {0}
orbits = []
while todo:
    x = min(todo)
    orbit = {translate(x,j,r) for j in range(11) for r in range(3)}
    assert orbit <= todo
    orbits.append((x, orbit))
    todo -= orbit
orbits.sort(key=lambda t: (t[0].bit_count(), t[0]))
print("five-column incidences, |K|, weight counts, nonzero orbits:",
      sum(map(len,five)), len(K), sorted(Counter(x.bit_count() for x in K).items()),
      len(orbits), flush=True)

# Choose a pair in the highest difference orbit used by a putative
# clique. XOR by its first endpoint, then translate grid coordinates:
# the pair is now 0,a. All differences must be in the orbit prefix.
def clique_test(words, allowed, target):
    words = sorted(words)
    deg = {x: sum(x != y and (x ^ y) in allowed for y in words) for x in words}
    words.sort(key=lambda x: (-deg[x], x))
    adj = [sum(1 << i for i,y in enumerate(words) if x != y and (x ^ y) in allowed)
           for x in words]
    calls = root_colors = 0
    def search(p, need, depth):
        nonlocal calls, root_colors
        calls += 1
        if p.bit_count() < need:
            return None
        if need == 1:
            return [words[(p & -p).bit_length()-1]]
        left = p
        order, bounds = [], []
        color = 0
        while left:
            color += 1
            q = left
            while q:
                bit = q & -q
                v = bit.bit_length()-1
                left ^= bit
                q = (q ^ bit) & ~adj[v]
                order.append(v)
                bounds.append(color)
        if depth == 0:
            root_colors = color
        for v,c in zip(reversed(order), reversed(bounds)):
            if c < need:
                break
            tail = search(p & adj[v], need-1, depth+1)
            if tail is not None:
                return [words[v]] + tail
            p ^= 1 << v
        return None
    found = search((1 << len(words))-1, target, 0)
    return found, calls, root_colors

allowed = {0}
stats = []
for a, orbit in orbits:
    allowed |= orbit
    common = {x for x in allowed if x not in (0,a) and (x ^ a) in allowed}
    tail, calls, colors = clique_test(common, allowed, 31)
    stats.append((a, len(common), colors, calls))
    if tail is not None:
        witness = [0,a] + tail
        assert len(set(witness)) == 33 and all((x ^ y) in K for x in witness for y in witness)
        print("verified 33-clique, bit index 3*column+row:", witness, flush=True)
        break
else:
    assert allowed == K
    print("NO 33-clique; one host attains 32. Exact kernel optimum 32.", flush=True)
print("orbit stats (representative, common neighbors, root colors or 0 if skipped, search nodes):",
      stats, flush=True)
```
