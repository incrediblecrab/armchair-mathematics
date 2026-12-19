```python
from collections import Counter
import itertools

N = 14
letters = "abc"
words = [""]
level = [""]
for _ in range(N):
    level = [s + a for s in level for a in letters if not s.endswith(a)]
    words.extend(level)
idx = {s: i for i, s in enumerate(words)}
size = len(words)
length = list(map(len, words))
maximal = [s.endswith("c") for s in words]

# down[v] contains one endpoint per deleted position, including all cancellations.
down = []
for s in words:
    row = []
    for i in range(len(s)):
        l, r = i - 1, i + 1
        while l >= 0 and r < len(s) and s[l] == s[r]:
            l -= 1
            r += 1
        row.append(idx[s[:l+1] + s[r:]])
    assert len(set(row)) == len(s)
    down.append(tuple(row))

prepend = {
    a: [idx[a+s] if len(s) < N and not s.startswith(a) else -1 for s in words]
    for a in letters
}
def extend(I, a):
    p = prepend[a]
    return I | {p[v] for v in I if p[v] >= 0}

degree = [0] * size
witness = [-1] * size
eligible = [0] * size
hidden = [0] * size
eligible_covers = [0] * size
longest_hidden = [0] * size
stats = [Counter() for _ in range(N+1)]
best = {}

def record(tag, key, w, x, z):
    if tag not in best or key < best[tag][0]:
        best[tag] = (key, (w, words[x], words[z]))

def visit(w, I):
    n = len(w)
    mult = 1 if n == 1 else 2  # swap a,b; take penultimate a
    st = stats[n]
    st["tops"] += mult
    for v in I:
        degree[v] = length[v]
        witness[v] = -1
        eligible[v] = hidden[v] = eligible_covers[v] = longest_hidden[v] = 0
    for v in I:
        for x in down[v]:
            degree[x] += 1
    assert min(degree[v] for v in I) >= n
    assert degree[idx[w]] == n

    # IDs increase with length. Propagate existence independently of eligibility.
    for v in sorted(I, reverse=True):
        positive = degree[v] > n
        if positive:
            witness[v] = v
        z = witness[v]
        if z < 0:
            continue
        for x in down[v]:
            witness[x] = z
            if positive and maximal[x] and degree[x] == n:
                gap = length[v] - length[x]
                if maximal[v]:
                    eligible[x] += 1
                    eligible_covers[x] += (gap == 1)
                else:
                    p = words[v][length[x]:]
                    assert words[v].startswith(words[x]) and gap % 2 and p == p[::-1]
                    hidden[x] += 1
                    longest_hidden[x] = max(longest_hidden[x], gap)

    for x in I:
        if not maximal[x]:
            continue
        st["bases"] += mult
        if degree[x] != n:
            continue
        st["zero"] += mult
        z = witness[x]
        if z == -1:
            assert eligible[x] == hidden[x] == 0
            continue
        st["decisive"] += mult
        key = (n, length[x], w, words[x])
        record("shortest decisive", key, w, x, z)
        st["eligible edges"] += mult * eligible[x]
        st["hidden edges"] += mult * hidden[x]
        if hidden[x]:
            st["with hidden"] += mult
            record("shortest hidden", key, w, x, z)
            record("longest hidden suffix", (-longest_hidden[x],) + key, w, x, z)
        if eligible[x] == 1:
            st["one eligible"] += mult
        if not eligible_covers[x]:
            st["no eligible cover"] += mult
        if not eligible[x]:
            st["failure with hidden" if hidden[x] else "failure with neither"] += mult
            record("counterexample", key, w, x, z)

    if n < N:
        for a in ("a" if n == 1 else letters):
            if a != w[0]:
                visit(a+w, extend(I, a))

visit("c", {idx[""], idx["c"]})
cols = ("tops", "bases", "zero", "decisive", "with hidden", "hidden edges",
        "eligible edges", "one eligible", "no eligible cover",
        "failure with hidden", "failure with neither")
print("length:", " | ".join(cols))
for n in range(1, N+1):
    assert stats[n]["tops"] == 2**(n-1)
    print(n, *(stats[n][k] for k in cols))
print("TOTAL", *(sum(st[k] for st in stats) for k in cols))

# Independent certificate for selected examples: subword masks and the direct
# definition, testing whether v*u^{-1} reduces to an odd palindrome.
def reduce_word(s):
    out = []
    for a in s:
        if out and out[-1] == a:
            out.pop()
        else:
            out.append(a)
    return "".join(out)

def certificate(w, x, z):
    I = {reduce_word("".join(sub)) for r in range(len(w)+1)
         for sub in itertools.combinations(w, r)}
    def edge(u, v):
        t = reduce_word(v + u[::-1])
        return len(t) % 2 == 1 and t == t[::-1]
    def d(u):
        return sum(edge(u, v) for v in I)
    def sub(u, v):
        it = iter(v)
        return all(a in it for a in u)
    assert x in I and z in I and sub(x, z) and d(x) == len(w) < d(z)
    up = sorted((v for v in I if len(v) > len(x) and edge(x, v)),
                key=lambda v: (len(v), v))
    assert all(sub(x, v) for v in up)
    print("w,x,z =", (w, x, z), "|I| =", len(I), "d(x),d(z) =", (d(x), d(z)))
    print("all eligible upward (word,degree):", [(v, d(v)) for v in up if v.endswith("c")])
    print("all ineligible upward (word,degree):", [(v, d(v)) for v in up if not v.endswith("c")])

seen = set()
for tag in ("counterexample", "shortest hidden", "longest hidden suffix", "shortest decisive"):
    if tag in best:
        case = best[tag][1]
        print(tag, case)
        if case not in seen:
            certificate(*case)
            seen.add(case)
```
