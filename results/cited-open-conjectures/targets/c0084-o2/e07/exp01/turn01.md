```python
from collections import Counter, deque

W = "12120121201212012121"
X = "20120121201212"
A = "201201201201212"
B = "212012012012012"
H = (1, 1, 1)

# State of v: v^{-1}H in simple-root evaluation coordinates. The strictly
# dominant H has trivial stabilizer, and v[i] < 0 detects a right descent.
def step(v, i, affine):
    a, b, c = v
    if i == 0:
        return -a, b if affine else b+a, c+a
    if i == 1:
        return a if affine else a+3*b, -b, c+3*b
    return a+c, b+c, -c

def value(word, affine, reduced=False):
    v = H
    for ch in word:
        i = int(ch)
        assert not reduced or v[i] > 0
        v = step(v, i, affine)
    return v

x0, da, db = (value(word, True, True) for word in (X, A, B))
assert da != db

def graph(w, affine):
    states, words, images, parents = [H], [""], [H], [None]
    ids = {H: 0}
    for ch in w:
        i = int(ch)
        for k in range(len(states)):
            if states[k][i] <= 0:
                continue
            v = step(states[k], i, affine)
            if v not in ids:
                ids[v] = len(states)
                states.append(v)
                words.append(words[k] + ch)
                images.append(step(images[k], i, True))
                parents.append((k, i))
    down = [()]
    up = [[] for _ in states]
    for k, (p, i) in enumerate(parents[1:], 1):
        # Deleting the last letter gives p; every other deletion appends
        # i to a deletion product of p, even if this shortens that product.
        ds = (p,) + tuple(ids[step(states[h], i, affine)] for h in down[p])
        assert len(set(ds)) == len(words[k])
        assert all(len(words[h]) < len(words[k]) for h in ds)
        down.append(ds)
        for h in ds:
            up[h].append(k)
    degree = [len(words[k]) + len(up[k]) for k in range(len(states))]
    assert min(degree) == len(w) and degree[ids[value(w, affine, True)]] == len(w)
    return states, words, images, up, degree

s, words, _, up, d = graph(W, True)
k = s.index(x0)
assert (len(s), d[k], len(up[k])) == (328, 20, 6)
assert {s[j]: d[j] for j in up[k] if d[j] > 20} == {da: 21, db: 21}
print("Affine control: 328 vertices, source degree 20, six neighbors, A and B degree 21.")

moves = [("01", "10"), ("020", "202"), ("121212", "212121")]
queue, seen, reps = deque([W]), {W}, {}
sizes = Counter()
while queue:
    w = queue.popleft()
    v = value(w, False, True)
    reps.setdefault(v, w)
    sizes[v] += 1
    for a, b in moves:
        for old, new in ((a, b), (b, a)):
            i = w.find(old)
            while i >= 0:
                u = w[:i] + new + w[i+len(old):]
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
                i = w.find(old, i+1)

tops = list(reps.values())
chosen = tops if len(tops) <= 32 else [tops[i*(len(tops)-1)//31] for i in range(32)]
print("Affine spellings / distinct lifted tops / tested:", len(seen), len(tops), len(chosen))
print("Component size -> count:", sorted(Counter(sizes.values()).items()))

def indices(sub, word):
    ans, start = [], 0
    for ch in sub:
        j = word.index(ch, start)
        ans.append(j+1)
        start = j+1
    return ans

def embedding(v, word):
    pos = []
    for j in reversed(range(len(word))):
        i = int(word[j])
        if v[i] < 0:
            pos.append(j+1)
            v = step(v, i, False)
    assert v == H
    return pos[::-1]

degree_hist, fibers, zero_fibers = Counter(), Counter(), Counter()
outcomes, distinct_x = Counter(), set()
examples = {}
for w in chosen:
    states, words, images, up, d = graph(w, False)
    sources = [k for k in range(len(states)) if len(words[k]) == 14 and images[k] == x0]
    local = Counter()
    for k in sources:
        distinct_x.add(states[k])
        star = up[k]
        det = [j for j in star if d[j] > 20]
        above, todo = {k}, [k]
        while todo:
            for j in up[todo.pop()]:
                if j not in above:
                    above.add(j)
                    todo.append(j)
        pos = sorted((j for j in above if j != k and d[j] > 20),
                     key=lambda j: (len(words[j]), words[j]))
        profile = (sum(images[j] == da for j in star), sum(images[j] == da for j in det),
                   sum(images[j] == db for j in star), sum(images[j] == db for j in det),
                   sum(images[j] not in (da, db) for j in det))
        fibers[profile] += 1
        degree_hist[d[k]] += 1
        if d[k] != 20:
            status = "source positive"
        elif not pos:
            status = "regular above"
        elif det:
            status = "detected"
        else:
            status = "WITNESS"
        local[status] += 1
        outcomes[status] += 1
        if d[k] == 20:
            zero_fibers[profile] += 1
        labels = []
        if w == W and "first seed lift" not in examples:
            labels.append("first seed lift")
        if status == "WITNESS" and status not in examples:
            labels.append(status)
        if status == "detected":
            score = (len(det), profile[1]+profile[3], -len(pos))
            if "fewest detectors" not in examples or score < examples["fewest detectors"][0]:
                labels.append("fewest detectors")
        if labels:
            z = pos[0] if pos else None
            info = dict(w=w, x=words[k], degree=d[k], interval_size=len(above),
                        strict_positives=len(pos), profile=profile,
                        star=sorted((words[j], len(up[j]), d[j],
                                     "A" if images[j] == da else "B" if images[j] == db else "-")
                                    for j in star))
            if z is not None:
                info.update(z=words[z], degree_z=d[z], up_z=len(up[z]),
                            z_positions_in_w=indices(words[z], w),
                            x_positions_in_z=embedding(states[k], words[z]))
            for label in labels:
                examples[label] = (score if label == "fewest detectors" else (), info)
    print("top", w, "|I_w|", len(states), "sources", len(sources), dict(local))

print("Distinct lifted sources:", len(distinct_x))
print("Source degree -> pair count:", sorted(degree_hist.items()))
print("Outcomes:", dict(outcomes))
print("Profiles (A neighbors, A positive, B neighbors, B positive, other positive) -> pair count")
print("All sources:", sorted(fibers.items()))
print("Degree-20 sources:", sorted(zero_fibers.items()))
for label, (_, info) in examples.items():
    print(label, "(star entries: word, upward count, degree, old fiber):", info)
```
