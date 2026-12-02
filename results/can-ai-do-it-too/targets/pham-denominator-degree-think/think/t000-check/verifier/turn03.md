```python
from collections import Counter
import sympy as S

P = "WWWBB" * (2 - 1) + "WWBBB"
p = len(P)
rot = [P[i:] + P[:i] for i in range(p)]
assert len(set(rot)) == p
x = S.symbols("x")

def root(w, k):
    m = len(w) * k
    return tuple(a for i, b in enumerate(w*k, 1)
                 if (a := m-i+int(b == "B")) > 0)

def beta(v):
    return tuple(sorted([len(v)] + [a-1 for a in v if a > 1], reverse=True))

roots = {root(w, 1) for w in rot}
v = root(P, 1)
seen = set()
while v not in seen:
    seen.add(v)
    v = beta(v)
assert seen == roots and v == root(P, 1)

# Explicitly enumerate every legal word within a short interval of labels.
# Equal-sized rows give one inverse choice, not one choice per copy.
def enumerate_words(cap, first_max, marker):
    tally = [Counter(), Counter()]
    def visit(limit, used_marker, depth):
        tally[used_marker][depth] += 1
        for j in cap:
            if j <= limit and cap[j]:
                cap[j] -= 1
                visit(j+2, used_marker or j == marker, depth+1)
                cap[j] += 1
    visit(first_max, False, 0)
    return tuple(sum(n*x**d for d,n in counts.items()) for counts in tally)

# Label j denotes an original row of size m-j. At a cut r, label r
# is absent and r-1 has capacity one. Any nonempty block of labels >r
# must follow r-1 and start with r+1, so at most one such block occurs.
A = B = 0
blocks = {}
for w in rot:
    m = 4*p
    v = root(w, 4)
    c = Counter(m-a for a in v)
    first_max = m-len(v)+1
    r = next(j for j in range(max(2,first_max), p+2) if c[j] == 0)
    assert c[r-1] == 1
    a,b = enumerate_words({j:c[j] for j in range(r+1)}, first_max, r-1)
    A += a
    B += b
    for base in (r, r+5, r+10):
        caps = tuple(c[base+i] for i in range(1,6))
        assert caps[-2:] == (1,0)
        if caps not in blocks:
            blocks[caps] = enumerate_words(dict(enumerate(caps,1)), 1, 4)

assert len(blocks) == 2 and len(set(blocks.values())) == 1
a,b = next(iter(blocks.values()))
print("prefix closed/open:", S.expand(A), ";", S.expand(B))
print("five-label blocks (closed/open):", blocks)

# Open continuations satisfy F=a+bF for either block. Inverse walks
# of length d count all vertices of level <=d, by determinism of beta.
H = S.cancel((1-x)*(A+B*a/(1-b)))
n,q = S.fraction(H)
q0 = q.subs(x,0)
n,q = S.expand(n/q0),S.expand(q/q0)
print("root:", root(P,1), "period:", len(seen))
print("numerator:", n, "denominator:", q)
print("degrees and gcd:", S.degree(n,x), S.degree(q,x), S.gcd(n,q))
```
