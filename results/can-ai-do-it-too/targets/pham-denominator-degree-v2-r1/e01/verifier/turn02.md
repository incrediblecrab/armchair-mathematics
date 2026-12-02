```python
from collections import Counter, defaultdict
import sympy as sp

P = tuple(int(c == "B") for c in "WWBBBWWWBB")
p, h = len(P), 25
k = h + 2
m = p*k
rotations = {P[i:] + P[:i] for i in range(p)}
assert len(rotations) == p
roots = {tuple(v for i,b in enumerate(r*k, 1) if (v := m-i+b) > 0)
         for r in rotations}

# Count through level 25 directly from the partition reverse rule.
# At time t, a surviving original row with offset e has size m+t-e.
# New rows have size <= t, whereas the partition length is >= m-1-t.
# Thus no new row can be played within the requested depth.
levels = [0]*(h+1)
for root in roots:
    freq = Counter(m-z for z in root if m-z <= 2*h)
    assert max(freq.values()) <= 2
    remaining = sum(1 << e for e in freq)
    doubled = sum(1 << e for e in freq if freq[e] == 2)
    first = 0
    for z in set(root):
        if z >= len(root)-1:
            i = root.index(z)
            child = tuple(a+1 for a in root[:i]+root[i+1:]) + (1,)*(z-len(root)+1)
            if child not in roots:
                first |= 1 << (m-z)
    states = {(remaining, doubled, first): 1}
    for t in range(h):
        levels[t] += sum(states.values())
        if t == h-1:
            levels[h] += sum(a.bit_count()*n for (_,_,a), n in states.items())
            break
        nxt = defaultdict(int)
        for (r, u, a), n in states.items():
            while a:
                b = a & -a
                a ^= b
                rr = r if u & b else r ^ b
                uu = u & ~b
                # Playing offset d leaves length m+t-d, so e <= d+2 next.
                # Two consecutive missing offsets above d can never be crossed.
                gaps = ~(rr | (rr >> 1)) & -(b << 1)
                keep = (gaps & -gaps)-1
                rr &= keep
                uu &= keep
                aa = rr & ((b << 3)-1)
                nxt[(rr, uu, aa) if aa else (0, 0, 0)] += n
        states = nxt

print("level counts 0..25:", levels)
# Fit a degree-five denominator using only levels above the theorem's
# numerator bound. Verify afterward whether the fit certifies an identity.
M = sp.Matrix([[levels[t-j] for j in range(1,6)] for t in range(21,26)])
q = [1] + list(M.inv() * sp.Matrix([-levels[t] for t in range(21,26)]))
x = sp.symbols("x")
D = sp.Poly(sum(v*x**j for j,v in enumerate(q)), x, domain=sp.QQ)
N = sp.Poly(sum(x**t * sum(q[j]*levels[t-j] for j in range(min(t,5)+1))
                for t in range(h+1)), x, domain=sp.QQ)
print("numerator:", N.as_expr(), "denominator:", D.as_expr())
print("gcd:", N.gcd(D).as_expr())
# If H=U/V as in Thm 1.2, U*D-V*N vanishes through degree h.
bound = max(2*p + D.degree(), p + N.degree())
print("upper bound on cross-product degree:", bound, "verified through:", h)
assert bound <= h
```
