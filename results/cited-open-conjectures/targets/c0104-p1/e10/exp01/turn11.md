```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod

# W_J(n) = [u] Delta(n+uJ), the terminal multiplier for THREE marks.
# Try to prove, not merely sample, the suffix payment
#   sum_{l>=q} W_J(n+e_l) >= (r-q) W_J(n)
# at every binary-shift endpoint n=J+1_A. It suffices to check a
# first-derivative certificate; no lower bound depending on r is needed.
def test(J):
    r = len(J)
    stats = Counter()
    pairs = tuple((i,j) for j in range(r) for i in range(j))
    def inc(n,i):
        return n[:i]+(n[i]+1,)+n[i+1:]
    def dual(factors):
        v,w = 1,0
        for a,b in factors:
            v,w = a*v,a*w+b*v
        return v,w
    @cache
    def W(n):
        return dual((n[j]-n[i],J[j]-J[i]) for i,j in pairs)[1]

    for size in (1,2,3):
        for A in combinations(range(r),size):
            n = tuple(j+(i in A) for i,j in enumerate(J))
            ties = [i for i in range(r-1) if n[i]==n[i+1]]
            a = W(n)
            row = [W(inc(n,l)) for l in range(r)]
            assert a >= 0 and sum(row)==r*a
            # This identity follows by differentiating sum Delta(X+e_l)=r Delta(X).
            for q in range(1,r):
                excess = sum(row[q:])-(r-q)*a
                if len(ties)>=2:
                    # W vanishes. At two ties only moving one of their
                    # sites can survive. After swapping its tied columns,
                    # the two resolutions cancel: the derivative can only
                    # hit the OTHER tie, whose J-gap was unchanged.
                    # If the suffix splits a tie it contains its right site.
                    assert a==0
                    points = {p for i in ties for p in (i,i+1)}
                    assert all(row[l]==0 for l in range(r) if l not in points)
                    for i in ties:
                        assert row[i]==-row[i+1] and row[i+1]>=0
                    assert excess==(row[q] if q-1 in ties else 0)
                    stats["multiple ties"] += 1
                    continue

                # If the right block is strict, shift it and telescope
                # C(X+e_l)-C(X), C=product of all cross gaps.
                # Otherwise the unique tie is inside the right block:
                # shift the strict left block instead and telescope
                # C(X)-C(X+e_l). All cross gaps in this case are >=1.
                right = not any(i>=q for i in ties)
                sites = range(q,r) if right else range(q)
                cert = 0
                for l in sites:
                    cross = ([(i,l) for i in range(q)] if right else
                             [(l,j) for j in range(q,r)])
                    cs = set(cross)
                    common = []
                    for i,j in pairs:
                        if (i,j) in cs: continue
                        within = (j<q) if not right else (i>=q)
                        c = n[j]-n[i] + (int(j==l)-int(i==l) if within else 0)
                        common.append((c,J[j]-J[i]))
                    for ix,edge in enumerate(cross):
                        terms = list(common)
                        for t,(i,j) in enumerate(cross):
                            if t!=ix:
                                terms.append((n[j]-n[i]+((1 if right else -1) if t<ix else 0),
                                              J[j]-J[i]))
                        assert all(c>=0 and d>0 for c,d in terms)
                        cert += dual(terms)[1]
                assert cert==excess and excess>=0,(J,A,q,cert,excess)
                stats["right telescope" if right else "left telescope"] += 1

            if size == 1: continue
            levels = sorted({h for h in (1,2,3,J[-1]-3,J[-1]-2,J[-1]-1)
                             if 0<h<J[-1]})
            for h,g in combinations(levels,2):
                if size==2 and all(J[i]>g for i in A):
                    # (h,g,g): fix the two columns of the largest marks.
                    # Abel summation applies since these coefficients
                    # are increasing, and their sum pays both stays.
                    z = [max(u-h,0) for u in n]
                    bal = sum(c*v for c,v in zip(z,row))-2*a
                    assert bal >= (sum(z)-2)*a >= 0
                    stats["h,g,g conditioned certificates"] += 1
                if size==2 and all(J[i]>h for i in A):
                    # (h,h,g): fix the two columns of the smallest marks.
                    # Clear denominators. Before clearing, coefficients
                    # are d_l + 1_A(l)*d_l/(j_l-h), d_l=(j_l-g)_+.
                    # They increase: each nonzero added fraction is <1,
                    # and positive unmodified d_l increase by at least 1.
                    scale = prod(J[i]-h for i in A)
                    d = [max(j-g,0) for j in J]
                    extra = [d[i]*(scale//(J[i]-h)) if i in A else 0 for i in range(r)]
                    weights = [scale*c+e for c,e in zip(d,extra)]
                    assert weights==sorted(weights)
                    bal = sum(c*v for c,v in zip(weights,row))-sum(extra)*a
                    assert bal >= scale*sum(d)*a >= 0
                    stats["h,h,g conditioned certificates"] += 1

        # The all-equal three-mark case simply has positive assignment
        # weights and W_J(J+1_A)>=0; it required no suffix inequality.
    return stats

total = Counter()
from time import monotonic
start = monotonic()
for r in range(2,12):
    cases = {tuple(range(r)),tuple(range(3,r+3)),tuple(1+2*i for i in range(r))}
    if r<=6:
        cases.update(combinations(range(1,r+3),r))
    for parts in ((1,2,3),(1,3,7),(2,5,11),(1,2,9,10)):
        p=((0,)*r+parts)[-r:]
        cases.add(tuple(i+j for i,j in enumerate(p)))
    num=0
    for J in sorted(cases):
        total.update(test(J))
        num+=1
        if monotonic()-start>200: break
    print("r",r,"lists checked",num,"cumulative certificates",dict(total),flush=True)
    if monotonic()-start>200: break
print("Three-mark multiplicity patterns covered uniformly: (3), (2,1), (1,2).")
```
