```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

E = 255
pts = [1 << i for i in range(8)]
pairs = [17, 34, 68, 136]
X = 85
Q = [i | j for i, j in combinations(pairs, 2) if i | j != X]
L = [i for i in range(256) if i.bit_count() == 2]
H = sorted(Q + [i for i in range(256) if i.bit_count() == 3
                and all(i & j != i for j in Q)])
proper = tuple(pts + L + H)
def rank(s):
    if s.bit_count() <= 2:
        return s.bit_count()
    return 3 if any(s & h == s for h in H) else 4

def C(n, k):
    return prod(n-i for i in range(k)) // factorial(k)

# D = sum t_F h_F, h_F = alpha - sum_{G proper, G >= F} x_G.
def simplicial(a, b, c):
    t = {l: b[l] for l in L}
    t.update({h: c[h] - sum(b[l] for l in L if h & l == l) for h in H})
    t[E] = a - sum(t.values())
    return {f: n for f, n in t.items() if n}

@cache
def chow(A, flag=()):
    if not A:
        assert len(flag) == 3
        return 1
    f = A[0]
    last = max((u for u in flag if u & f != f), key=int.bit_count, default=0)
    bit = (f & ~last) & -(f & ~last)
    # This representative follows directly from J and has zero
    # coefficient on every member of the current flag.
    return sum(chow(A[1:], tuple(sorted((*flag, s))))
               for s in proper if s & bit and s & f != f
               and all(s & u in (s, u) for u in flag))

@cache
def dhr(A):
    for k in range(1, len(A)+1):
        for sub in combinations(A, k):
            u = 0
            for f in sub:
                u |= f
            if rank(u) <= k:
                return False
    return True

def ring_vp(a, b, c):
    t = simplicial(a, b, c)
    v = chi = 0
    # In the LLPP simplicial K presentation eta_F=1-[L_F^{-1}].
    # chi(product eta_F) is the dragon Hall-Rado indicator.
    # Expand product (1-eta_F)^t_F, including negative t_F exactly.
    for k in range(4):
        for A in combinations_with_replacement(sorted(t), k):
            mult = Counter(A)
            if dhr(A):
                chi += (-1)**k * prod(C(t[f], m) for f, m in mult.items())
            if k == 3:
                v += (6 // prod(factorial(m) for m in mult.values())
                      * prod(t[f]**m for f,m in mult.items()) * chow(A))
    return v, -chi

def table(a, b, c):
    v = a**3 - sum(n**3 for n in c.values())
    p = C(a-1, 3) - sum(C(n, 3) for n in c.values())
    for l, n in b.items():
        pen = [h for h in H if l & h == l]
        d = a + (len(pen)-1)*n - sum(c[h] for h in pen)
        v += (len(pen)-1)*n**3 - 3*d*n*n
        p += (len(pen)-1)*C(n, 3) + (1-d)*C(n, 2)
    return v, p

# Two heavy lines in X, no common plane. This directly tests whether
# their negative corrections survive the transition to positive volume.
i,j = pairs[0],pairs[2]
assert i|j == X and rank(X)==4
for u,v in [(2,2),(2,3),(3,5),(11,17)]:
    b = {l: u*(l==i)+v*(l==j) for l in L}
    c = {h: u*(h&i==i)+v*(h&j==j) for h in H}
    for z in range(6):
        a = z+u+v
        ans = ring_vp(a,b,c)
        exact = (z**3+3*(u+v)*z*z+6*u*v*z,
                 C(z-1,3)+(u+v)*C(z-1,2)+u*v*(z-1))
        assert ans == table(a,b,c) == exact
        if z <= 2:
            print("two heavy lines (u,v,z) =", (u,v,z), "Chow V, K signed chi =", ans)
        # Exact witnesses on EVERY proper interval, not just maximal flags.
        # Each generator h_F has the Boolean height 1{F <= flat}.
        for g in (*proper,E):
            for d in (0,*proper):
                if d == g or d&g != d:
                    continue
                w = dict.fromkeys((p for p in pts if p&g and not p&d),0)
                ht = lambda s: z*(s==E)+u*(s&i==i)+v*(s&j==j)
                for f,coef in ((E,z),(i,u),(j,v)):
                    if f&g==f and f&d!=f:
                        q = f & ~d
                        w[q & -q] += coef
                assert sum(w.values()) == ht(g)-ht(d)
                assert all(sum(x for p,x in w.items() if p&s)>=ht(s)-ht(d)
                           for s in proper if s&g==s and s&d==d)

# Independently audit a non-nef near-hit, including its sign in K(M).
bb = [2,0,2,0,0,0,1,0,0,0,0,2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0]
cc = [4,2,0,2,1,2,0,0,0,0,0,5,0,0,2,2,0,0,1,0,2,0,2,4,2,2,2,0,2,0,0,3,0,0,2,0,0,0,2,0,2]
b = dict(zip(L,bb,strict=True)); c = dict(zip(H,cc,strict=True))
assert ring_vp(7,b,c)==table(7,b,c)==(4,-1)
p = 1
hs = (7,97,153)
assert all(h&p for h in hs) and all(h&j==p for h,j in combinations(hs,2))
assert sum(c[h] for h in hs)==9
print("non-nef near-hit, independently in Chow and K:",ring_vp(7,b,c),
      "interval [1,255] disjoint demands",[(h^p,c[h]) for h in hs],"budget 7")

# Uniform outer shell, not just the previously scanned heights. With
# m=a-t, t<=2, every other line has b<=t-1 for a big divisor. Planes
# off the pencil have c<=t. In the pencil write c=m+e; sum e<=t and
# e<t by unsaturation. Check coefficientwise (degree <=3 in m).
for t in (1,2):
    for k in sorted({sum(l&h==l for h in H) for l in L}):
        for es in combinations_with_replacement(range(t),k):
            if sum(es)>t:
                continue
            for m in (2,3,4,5):
                assert (C(m+t-1,3)-sum(C(m+e,3) for e in es)
                        +(k-1)*C(m,3)+(1-t+sum(es))*C(m,2)) == 0
print("all-a shell a-max b <= 2: signed chi polynomial identically zero")
print("last full search, exactly rejected negative positive-cube closures:",
      {8:sum([82016,85082,61064,163628,107908,420,262,193,1806,689,2]),
       9:sum([46779,44120,33888,103946,64468,17,47,2,170,74])})
```
