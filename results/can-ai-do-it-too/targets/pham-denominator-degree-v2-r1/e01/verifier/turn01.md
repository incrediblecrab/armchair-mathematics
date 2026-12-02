```python
from collections import Counter
import sympy as sp

P = "WWBBBWWWBB"
bits = tuple(int(c == "B") for c in P)
p = len(bits)
rot = [bits[i:] + bits[:i] for i in range(p)]
print("distinct rotations:", len(set(rot)))

# First count actual partitions, without offsets or a proposed recurrence.
h, k = 12, 14
m = k*p
roots = {tuple(v for i,b in enumerate(r*k, 1) if (v := m-i+b) > 0) for r in rot}
def beta(q):
    return tuple(sorted([len(q)] + [z-1 for z in q if z > 1], reverse=True))
assert {beta(q) for q in roots} == roots
actual = [0]*(h+1)
def walk(q, t):
    actual[t] += 1
    if t == h:
        return
    for i, z in enumerate(q):
        if z < len(q)-1:
            break
        if i and z == q[i-1]:
            continue
        child = tuple(a+1 for a in q[:i]+q[i+1:]) + (1,)*(z-len(q)+1)
        if t < 2:
            assert beta(child) == q
        if child not in roots:
            walk(child, t+1)
for q in roots:
    walk(q, 0)
print("literal reverse levels:", actual)

# Extract the two runs-of-white followed by runs-of-black blocks from P.
cuts = [i for i in range(p) if bits[i-1] == 1 and bits[i] == 0]
assert cuts[0] == 0
blocks = [bits[a:b] for a,b in zip(cuts, cuts[1:] + [p])]
x = sp.symbols("x")
def enumerate_local(offsets, first, gate):
    counts, hits = Counter(), Counter()
    def visit(rest, last, length, hit):
        counts[length] += 1
        if hit:
            hits[length] += 1
        for e in sorted(set(rest)):
            if not (e in first if last is None else e <= last+2):
                continue
            j = rest.index(e)
            visit(rest[:j]+rest[j+1:], e, length+1, hit or e == gate)
    visit(offsets, None, 0, False)
    return tuple(sum(n*x**d for d,n in hist.items()) for hist in (counts,hits))

A, Y, C, E = [], [], [], []
for start, b in zip(cuts, blocks):
    s = tuple(i-bit for i,bit in enumerate(b, 1))
    u,v = enumerate_local(s, {s[0]}, s[-1])
    A.append(u-1)
    Y.append(v)
    c = e = 0
    for j in range(len(b)):
        bound = j+2-bits[(start+j-1)%p]
        first = {a for a in s[j:] if a <= bound} - {s[j]}
        assert bound < len(b)+1
        u,v = enumerate_local(s[j:], first, s[-1])
        c += u
        e += v
    C.append(c)
    E.append(e)
    print("offsets, A, Y, C, E:", s,A[-1],Y[-1],c,e)

# Allow the two fresh-block continuation functions to be different.
T = [sp.cancel((A[i]+Y[i]*A[1-i])/(1-Y[i]*Y[1-i])) for i in range(2)]
H = sp.cancel(sum(C[i]+E[i]*T[1-i] for i in range(2)))
n,d = map(sp.expand, sp.fraction(H))
scale = d.subs(x,0)
n,d = sp.expand(n/scale),sp.expand(d/scale)
print("normalized numerator and denominator:", n,d)
print("gcd over Q:", sp.gcd(n,d))
coeff = []
for t in range(h+1):
    coeff.append(n.coeff(x,t) - sum(d.coeff(x,j)*coeff[t-j] for j in range(1,t+1)))
print("agrees with literal reverse levels:", coeff == actual)
```

