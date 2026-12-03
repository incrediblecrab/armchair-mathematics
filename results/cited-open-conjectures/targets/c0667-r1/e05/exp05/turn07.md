```python
from fractions import Fraction
from math import isqrt

# Close the k=0 boundary of the same split construction. Write d=L-s.
# If d>=2, reclassifying v0 as a leaf of v1 gives a previously tested
# positive-load split (1,b,c,d-1,s), where c=m-b.
# If d=1, reclassifying v0 gives a path with endpoint loads b+1 and c.
# Equal loads give an actual balanced comet, not a counterexample.
counts = [0, 0, 0, 0]
for n in range(21, 200):
    # Theorem 3.1 applied to C(5,n-10).
    U = Fraction(1, 2**(n-12))
    assert 3*U < Fraction(1, 162)
    for h in range(2, n-2):
        for c in range(1, min(h, n-h-2)+1):
            s = n-h-c-1
            assert s >= 1
            if h == c:
                counts[0] += 1
            elif c >= 3:
                # The h hub contains K_{1,h+1}. Deleting it leaves a
                # finite c broom and isolated leaves. On that broom the
                # decaying geometric supersolution has energy c/sqrt(c-1).
                # Thus g >= sqrt(c+2)-c/sqrt(c-1)
                #         > (c-2)/(2*(c-1)*sqrt(c+2)) > 1/162.
                assert (162*(c-2))**2 > 4*(c-1)**2*(c+2)
                counts[1] += 1
            elif h >= 3:
                # Properly contains K_{1,4}, so R>2. Deleting the h hub
                # leaves a broom of radius <=2 (constant handle values,
                # half at each of at most two hub leaves). Lemma 5.1.
                counts[2] += 1
            else:
                # h=2,c=1 is Y(1,1,n-3). Lemma 5.1's path formula.
                assert (h,c) == (2,1) and Fraction(8,(n-1)**2) > 3*U
                counts[3] += 1
print("k=0,d=1 tuples up to reflection: actual comets, c>=3 losses,"
      " c<=2<h losses, Y losses:", counts)
print("All unbalanced boundary endpoint pairs have g/G_n > 3.")

# Resolve the three overlapping 10^-6 ratio boxes from the fixed (7,8)
# sweep, using exact full-path characteristic leading-minor counts.
Q = 1 << 180
def above(a, p):
    h = min(p & -p, Q)
    x2, q2 = (p//h)**2, (Q//h)**2
    off2 = x2*q2
    prev, cur, last, cnt = 0, 1, 1, 0
    for v in a:
        prev, cur = cur, (x2-v*q2)*cur-off2*prev
        if cur:
            sg = 1 if cur>0 else -1
            cnt += sg != last
            last = sg
    return cnt

def gap(a):
    brackets = []
    for rank in (1, 2):
        l, r = 0, (max(a)+3)*Q
        while r-l > 1:
            p = (l+r)//2
            if above(a,p) >= rank: l = p
            else: r = p
        assert above(a,l) >= rank > above(a,r)
        brackets.append((l,r))
    (l1,r1),(l2,r2) = brackets
    return l1-r2,r1-l2

def decimal_box(g, digits):
    return (g[0]*10**digits).__floor__(), (g[1]*10**digits).__ceil__()

ratios = {}
for n in (36,38,40):
    L = n-16
    a = [0]*(L+1)
    a[0], a[L//2], a[L] = 7,1,7
    g = gap(a)
    comets = []
    for j in range((n-2)//2+1):
        a = [0]*(n-2*j)
        a[0] = a[-1] = j
        comets.append(gap(a))
    G = min(v[0] for v in comets), min(v[1] for v in comets)
    assert [j for j,v in enumerate(comets) if v[0]<=G[1]] == [7]
    ratios[n] = Fraction(g[0],G[1]), Fraction(g[1],G[0])
    print(n, "10^18 times central split/comet gap ratio:",
          decimal_box(ratios[n],18))
limit = min(v[1] for v in ratios.values())
print("closest fixed-(7,8) order across 21..199:",
      [n for n,v in ratios.items() if v[0]<=limit])
```
