```python
from sympy import QQ, GF
from sympy.polys.fields import field

# Verify the construction directly in Lambda_{10,q} using (1), without
# using the matching-polynomial criterion as the closure test.
def certify(F, c):
    zero, one = F.zero, F.one
    assert len(c) == 7 and all(c)
    w = [one]
    for ci in c[:6]:
        w.append(one / (ci*w[-1]))
    h = one / (c[6]*w[-1]*w[0])
    inc = w + [h*a if j % 2 == 0 else a/h for j, a in enumerate(w)]
    assert all(inc)

    def rhs(l, r, i):
        return r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]

    def edge(l, r):
        return (l[1] == l[2] and r[1] == zero
                and all(l[i]+r[i] == rhs(l, r, i) for i in range(2, 11)))

    L = [[zero]*11]
    R = [[zero]*11]
    for u, v in zip(inc[::2], inc[1::2]):
        l, r = [zero]*11, R[-1]
        l[0] = L[-1][0] + u
        for i in range(2, 11):
            l[i] = rhs(l, r, i) - r[i]
            if i == 2:
                l[1] = l[2]
        assert edge(l, r)
        r = [zero]*11
        r[0] = R[-1][0] + v
        for i in range(2, 11):
            r[i] = rhs(l, r, i) - l[i]
        assert edge(l, r)
        L.append(l)
        R.append(r)

    assert L[7] == L[0] and R[7] == R[0]
    assert all(L[i] != L[j] and R[i] != R[j]
               for i in range(7) for j in range(i))
    return inc, [l[0] for l in L], [r[0] for r in R]

def generic(x, one):
    d = 14*one/x
    b = -x*(x*x+7*x+14*one)/(x*x-14*one)
    return [one+x, one+b, one-b*d/x, one+d, one, one, one]

F, x = field("x", QQ)
certify(F, generic(x, F.one))
print("Q(x), generic J(x) != 0: equation (1) closes at both zero vertices")

F, x = field("x", GF(2))
one = F.one
certify(F, [one, one+x, x, one, one, one, one])
print("F_2(x), x != 0,1: equation (1) closes at both zero vertices")

F = GF(7)
inc, _, _ = certify(F, [F.one]*7)
print("F_7, unchanged weights: certified type", list(map(int, inc)))

F = GF(11)
c = generic(F.one, F.one)
inc, X, Y = certify(F, c)
for label, row in [("weights", c), ("type", inc), ("left colors", X), ("right colors", Y)]:
    print("q=11, x=1,", label, list(map(int, row)))
```
