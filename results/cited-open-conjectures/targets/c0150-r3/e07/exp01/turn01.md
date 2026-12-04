```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod

# A rooted tree is the sorted tuple of its rooted child trees.
def attach(parent, child):
    return tuple(sorted(parent + (child,)))

@cache
def grow(t):
    out = {attach(t, ())}
    for i, child in enumerate(t):
        rest = t[:i] + t[i + 1:]
        out.update(attach(rest, u) for u in grow(child))
    return frozenset(out)

levels = [[()]]
for _ in range(7):
    levels.append(sorted(set().union(*(grow(t) for t in levels[-1]))))
counts = list(map(len, levels))
assert counts == [1, 1, 2, 4, 9, 20, 48, 115]
blocks = [(n, t) for n, level in enumerate(levels, 1) for t in level]

def cut_signatures(word):
    signatures = Counter()
    for mask in range(16):
        parts = [word[0]]
        for k, (a, b) in enumerate(word[1:]):
            if mask & (1 << k):
                i, j = parts[-1]
                parts[-1] = (i + a, j + b)
            else:
                parts.append((a, b))
        signatures[tuple(sorted(parts))] += 1
    return signatures

f, g, fg = (1, 0), (0, 1), (1, 1)
cuts = cut_signatures((f, g, f, fg, g))
assert cuts == cut_signatures((g, f, g, fg, f))
print("rooted counts:", counts)
print("weighted cut patterns, distinct signatures:", sum(cuts.values()), len(cuts))

class Evaluation:
    def __init__(self, q, p):
        self.p = p
        factors = [(1 - pow(q, k, p)) % p for k in range(1, 49)]
        self.D48 = prod(factors) % p
        assert self.D48 != 0
        self.inv = [0] + [pow(x, -1, p) for x in factors]

    def L(self, h):
        assert h[0] == 0 and len(h) <= len(self.inv)
        return sum(x * y for x, y in zip(h, self.inv)) % self.p

    def join(self, f, h, sh):
        # Root remains on the f side: f(z) * (L(h) - h(z)).
        out = [0] * (len(f) + len(h) - 1)
        for i, x in enumerate(f):
            if x:
                out[i] += x * sh
                for j in range(1, len(h)):
                    out[i + j] -= x * h[j]
        return tuple(v % self.p for v in out)

    @cache
    def profile(self, t):
        h = (0, 1)
        for child in t:
            h = self.join(h, *self.profile(child))
        return h, self.L(h)

    def path(self, word):
        h = word[0]
        for block in word[1:]:
            h = self.join(block, h, self.L(h))
        return self.L(h)

    def residual(self, a, b):
        f, sa = self.profile(a)
        g, sb = self.profile(b)
        return (sb * self.path((f, g, f, f, g))
                - sa * self.path((g, f, g, g, f))) % self.p

def lifted(a, b):
    t = a
    for block in (b, a, attach(a, b), b):
        t = attach(block, t)
    return t

def code(t):
    return "(" + "".join(map(code, t)) + ")"

first = Evaluation(3, 998244353)
second = Evaluation(7, 167772161)
print("D48 at first and second points:", first.D48, second.D48)

tested, ties1, ties2 = Counter(), Counter(), Counter()
cert1 = cert2 = 1
samples, survivors = {}, []
for (na, a), (nb, b) in combinations(blocks, 2):
    n = 3 * (na + nb)
    if n <= 22:
        continue
    tested[n] += 1
    d = first.residual(a, b)
    if n not in samples or not d:
        left = first.profile(lifted(a, b))[1]
        right = first.profile(lifted(b, a))[1]
        assert (left - right) % first.p == d
        samples.setdefault(n, (code(a), code(b), left, right))
    if d:
        cert1 = cert1 * d * d % first.p
    else:
        ties1[n] += 1
        e = second.residual(a, b)
        left = second.profile(lifted(a, b))[1]
        right = second.profile(lifted(b, a))[1]
        assert (left - right) % second.p == e
        if e:
            cert2 = cert2 * e * e % second.p
        else:
            ties2[n] += 1
            survivors.append((n, code(a), code(b)))

print("n, pairs, first ties, second ties:")
for n in sorted(tested):
    print(n, tested[n], ties1[n], ties2[n])
print("totals:", sum(tested.values()), sum(ties1.values()), sum(ties2.values()))
print("products of squared nonzero residuals at the two stages:", cert1, cert2)
print("order-48 control (rooted codes A,B; ordinary S_left,S_right mod first prime):",
      samples[48])
print("two-stage survivors (n, rooted codes A,B):", survivors)
```
