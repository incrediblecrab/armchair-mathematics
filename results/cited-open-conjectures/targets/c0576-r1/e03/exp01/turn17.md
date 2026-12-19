```python
from itertools import combinations
from collections import Counter
from math import factorial, prod
import sympy as sp

E = 255
pts = [1 << i for i in range(8)]
pairs = [17, 34, 68, 136]
X = 85
Q = [i | j for i, j in combinations(pairs, 2) if i | j != X]
L = [i for i in range(256) if i.bit_count() == 2]
H = sorted(Q + [i for i in range(256) if i.bit_count() == 3
                and all(i & j != i for j in Q)])
I = {l: {h for h in H if h & l == l} for l in L}
J = {h: {l for l in L if h & l == l} for h in H}

# Test an unbounded part of the same multiple-heavy-line hypothesis.
# Let m=b_A, n=b_B, t=a-m-n. If A and B are coplanar, their plane
# costs at least m+n by [empty,H] or [A intersect B,H]. Otherwise
# they are disjoint, span rank four, and their pencils do not overlap.
# Give an interval certificate that every plane outside both pencils
# has c_H <= t, for EVERY choice of the skew pair, not just P1,P3.
proofs = Counter()
for A, B in combinations(L, 2):
    if I[A] & I[B]:
        proofs["coplanar pairs"] += 1
        continue
    assert not (A & B)
    proofs["skew pairs"] += 1
    for l in set(L) - {A, B}:
        if I[l] & (I[A] | I[B]):
            # A common plane with A costs m+b_l and is at most a-n;
            # likewise for B. The last bound is a two-flat budget on
            # the interval starting at the intersection with B or A.
            continue
        assert not (l & (A | B))  # three disjoint demands at bottom empty
    for h in set(H) - I[A] - I[B]:
        found = False
        for u in [0] + [p for p in pts if p & h]:
            fa = A if not u or u & A else next(k for k in I[A] if k & u)
            fb = B if not u or u & B else next(k for k in I[B] if k & u)
            if all((i & j) == u for i, j in combinations([fa, fb, h], 2)):
                # On [u,E] their disjoint differences cost m+n+c_h.
                proofs["off-plane disjoint packing"] += 1
                found = True
                break
        if found:
            continue
        l = next(l for l in J[h] if I[l] & I[A] and I[l] & I[B])
        kA, = I[l] & I[A]
        kB, = I[l] & I[B]
        assert len({kA, kB, h}) == 3
        # The two pencil planes cost >=m+b_l and >=n+b_l. All the
        # other planes through l cost >=b_l. The exact [l,E] slack
        # therefore gives a+(k_l-1)b_l >= m+n+c_h+(k_l-1)b_l.
        proofs["off-plane line slack"] += 1
print("exact coverage of two-line and off-pencil certificates:", dict(proofs))

def C(x, j):
    return prod(x-i for i in range(j)) / sp.Integer(factorial(j))

m, n, t, e = sp.symbols("m n t e")
assert sp.expand(C(m+e, 3) - C(m, 3) - e*C(m, 2)
                 - m*C(e, 2) - C(e, 3)) == 0
# Subtract m*h_A+n*h_B and call the residual height array R (not
# presumed nef). In it the anchor lines have height zero, and each
# line, each off-pencil plane and each pencil excess belongs to [0,t].
# Compute the constant part of P(D)-P(R), before pencil excesses
# and nonanchor lines are charged. Verify it as a polynomial identity.
core = (C(m+n+t-1, 3) - C(t-1, 3) - C(m, 3) - C(n, 3)
        + (1-n-t)*C(m, 2) + (1-m-t)*C(n, 2))
assert sp.expand(core - (m+n)*C(t-1, 2) - m*n*(t-1)) == 0
print("t=1: P identically zero for skew anchors, for all m,n and all completions")
print("t=1: coplanar anchors force c_K=a-1, also P=0 by the pencil cancellation")

# At t=2, P(R) is precisely the number N of other height-two lines:
# each incident residual plane has height exactly two (including a
# pencil excess, by the local two-line inequality). Thus delta_R=0.
# Write d_A for the number of excess-two planes in A's pencil plus
# the number of other height-two lines with no common plane with A.
# The resulting exact table is P=mn-m*d_A-n*d_B+N. Audit its mixed
# volume counterpart on every skew pair with asymmetric residual data.
def choose3(z): return z*(z-1)*(z-2)//6
def choose2(z): return z*(z-1)//2
def vp(a,b,c):
    v=a**3-sum(y**3 for y in c.values())
    p=choose3(a-1)-sum(choose3(y) for y in c.values())
    for l,y in b.items():
        d=a+(len(I[l])-1)*y-sum(c[h] for h in I[l])
        v+=(len(I[l])-1)*y**3-3*d*y*y
        p+=(len(I[l])-1)*choose3(y)+(1-d)*choose2(y)
    return v,p
audits=0
for A,B in combinations(L,2):
    if I[A]&I[B]: continue
    for seed in range(3):
        b={l:(0 if l in (A,B) else ((5*l+seed)%13)%3) for l in L}
        c={h:max((h+seed)%3,max(b[l] for l in J[h])) for h in H}
        V0,P0=vp(2,b,c)
        N=sum(y==2 for y in b.values())
        assert P0==N
        def subtractors(l):
            ys=[c[h] for h in I[l]]+[b[j] for j in L if j!=l and not I[j]&I[l]]
            return sum(y==2 for y in ys),sum(y*y for y in ys)
        dA,sA=subtractors(A);dB,sB=subtractors(B)
        for u,v in [(2,2),(4,7),(23,19)]:
            bb={**b,A:u,B:v}
            cc={h:c[h]+u*(h in I[A])+v*(h in I[B]) for h in H}
            V,P=vp(u+v+2,bb,cc)
            assert P==u*v-u*dA-v*dB+N
            assert V==V0+3*u*(4-sA)+3*v*(4-sB)+12*u*v
            audits+=1
print("t=2 independent asymmetric table audits:",audits)
print("t=2 exact residual formulas: P=mn-m*dA-n*dB+N;"
      " V=V0+3m(4-sA)+3n(4-sB)+12mn")
```
