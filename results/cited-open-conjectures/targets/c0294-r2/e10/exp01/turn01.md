```python
from itertools import combinations_with_replacement, product
from math import comb, prod
from fractions import Fraction

g = (8, 8, 5, 3, 1, 0, 0)
q = comb(9, 3)
rows = []
for x in combinations_with_replacement(range(10), 4):
    if sum(x) != 18:
        continue
    P = [1]
    for a in x:
        Q = [comb(a, j) * comb(9-a, 3-j) for j in range(4)]
        R = [0] * (len(P) + 3)
        for i, u in enumerate(P):
            for j, w in enumerate(Q):
                R[i+j] += u*w
        P = R
    assert sum(P) == q**4
    rows.append((sum(n*g[min(s, 12-s)] for s,n in enumerate(P)), x, P))
M = max(z[0] for z in rows)
print("profiles:", len(rows), "maximizers and coefficient vectors:",
      [(x,p) for m,x,p in rows if m == M])
print("M:", M, "15M:", 15*M, "8q^4:", 8*q**4, "mean upper bound:", Fraction(15*M,q**4))
print("conditional lower bound on Hamiltonian selections:", q**5-(15*q*M)//8)

# Can a 2-cut of D-v survive the degree-sum bounds? A receives no arcs
# from B. Capacities count internal arcs and possible arcs to the deleted
# vertices. The contribution of v itself is known exactly in both sums.
def profiles():
    for a in product(range(4), repeat=5):
        if 0 < sum(a) < 12:
            yield a
av = list(profiles())
for case, incoming in [('same',(0,2,0,0,0)), ('different',(0,1,1,0,0))]:
    caps = (2,3,3,3,3)
    survivors = set()
    for t in product(range(3), repeat=5):
        if sum(t) != 2:
            continue
        for a in av:
            b = tuple(c-i-j for c,i,j in zip(caps,t,a))
            if min(b)<0 or not sum(b):
                continue
            def E(s):
                h=sum(s)
                return comb(h,2)-sum(comb(u,2) for u in s)+2*h-sum(u*z for u,z in zip(s,t))
            # Assign the two distinguished inneighbors among A,T,B.
            for ia in product(*(range(min(u,i)+1) for u,i in zip(a,incoming))):
                for it in product(*(range(min(u,i-j)+1) for u,i,j in zip(t,incoming,ia))):
                    ib = tuple(i-j-k for i,j,k in zip(incoming,ia,it))
                    if any(i>u for i,u in zip(ib,b)):
                        continue
                    ea=E(a)+sum(a)-a[0]-sum(ia)
                    eb=E(b)+sum(ib)
                    da=max(0,5*sum(a)-ea)
                    db=max(0,5*sum(b)-eb)
                    if da<=sum(a) and db<=sum(b) and da+db<=2:
                        survivors.add((sum(a),sum(b)))
    print(case, "D-v 2-cut sizes not excluded by degree sums:", sorted(survivors))
```
