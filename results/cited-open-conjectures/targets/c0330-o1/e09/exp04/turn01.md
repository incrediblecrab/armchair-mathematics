```python
from math import comb

# (k, m, d, r, P); None means the ledger permits only small distances.
ledger = [
    (5,11,7,1,6), (5,12,8,2,6), (5,13,8,1,8),
    (6,13,8,0,None), (6,14,9,1,None), (6,15,9,0,9),
    (6,15,10,2,9), (6,16,11,3,8), (6,17,10,0,10), (6,17,11,2,10),
    (7,14,9,0,None), (7,15,10,1,None), (7,16,11,2,None), (7,17,11,1,None),
]

large, small = {}, {}
large_survivors, small_survivors = [], []
print("k m d | D0 lambda0 | (p,T,Z,margin) | r u small_margin")
for k, m, d, r, P in ledger:
    o, L = m - k, comb(k - 1, 2)
    D0 = comb(m - 1, 2) + (2 if k == 5 else 1)
    # Check against the first violating complement edge count, using Theorem 2.1.
    sat_path = (5*m - 4 + 5)//6 if k == 5 else m - m//{6:10, 7:14}[k]
    assert D0 == comb(m, 2) - sat_path + 1
    lam = o*d + L + 1 - D0
    cases = []
    if P is not None:
        T = k - 1 + o - P
        for p in range(P, o + 1):
            Z = p*p + (o-p)*d + 2*(L+1) - D0
            margin = (p-T)*(T+1) - Z
            large[k,m,d,p] = margin
            cases.append((p,T,Z,margin))

            # Independently enumerate Venn region sizes for a possible repair
            # outsider set C. Ignore endpoint exclusions to allow more solutions.
            need = T + 1 - (k - 1)
            possible_C = any(
                i + x + y <= o
                and (o-i-x <= r or o-i-x >= P)
                and (o-i-y <= r or o-i-y >= P)
                for i in range(o-p+1)       # |C intersect A intersect B|
                for x in range(need, p+1)   # |C intersect (A minus B)|
                for y in range(need, p+1)   # |C intersect (B minus A)|
            )
            if not (p > T and P > 2*r and margin > 0 and not possible_C):
                large_survivors.append((k,m,d,p))

    u = d - k + 1 - r
    gap = o*(u+1) - 2*lam
    small[k,m,d,r] = (u,gap)
    # Test the original inequalities as well as their combined margin.
    for j in range(o+1):
        for U in range(max(0,(o-j)*u), lam+1):
            for e in range(lam-U+1):
                if o*u+j <= U+2*e:
                    small_survivors.append((k,m,d,r,j,U,e))
    print(k,m,d,"|",D0,lam,"|",cases,"|",r,u,gap)

g = min(large.values())
h = min(gap for u,gap in small.values())
print("Large cases:", len(large), "minimum margin:", g,
      "at", [row for row,v in large.items() if v == g])
print("Small rows:", len(small), "minimum u:", min(u for u,gap in small.values()),
      "minimum violation:", h, "at", [row for row,(u,gap) in small.items() if gap == h])
print("Large survivors:", large_survivors, "small integer witnesses:", small_survivors)
```
