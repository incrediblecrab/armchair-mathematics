```python
from itertools import combinations_with_replacement as cwr, product
from collections import Counter, defaultdict
from math import comb

w = (48, 48, 30, 13, 6, 0, 0)
q = comb(12, 3)
scores = []
for x in cwr(range(13), 4):
    if sum(x) != 24:
        continue
    p = [1]
    for a in x:
        f = [comb(a, j) * comb(12-a, 3-j) for j in range(4)]
        h = [0] * (len(p)+3)
        for i, u in enumerate(p):
            for j, v in enumerate(f):
                h[i+j] += u*v
        p = h
    assert sum(p) == q**4
    scores.append((sum(v*w[min(i,12-i)] for i,v in enumerate(p)), x))
scores.sort(reverse=True)
M = scores[0][0]
print("profile count, top three:", len(scores), scores[:3])
print("margin, guaranteed low-weight selections:", 48*q**4-15*M, q**5-(15*q*M)//48)
new = [(a,b,c) for a,b,c in product(range(16), repeat=3) if a+b+c <= 15
       and 30*a+13*b+6*c < 48 <= 30*a+15*b+6*c]
print("new triples:", new)
assert M == 7398680000 and set(new) == {(0,2,3),(0,3,1)}

# A Hall witness has |X|+|Y|=16 and no arc X->Y. Put
# A=X\Y, B=Y\X, I=X intersect Y, T=outside X union Y.
# I is contained in one class, |I|=|T|+1, and B->I->A, B->A
# wherever the endpoints are in different classes. An ordinary cut
# has the same B->A restriction with I empty and |T|<=2.
columns = [(a,b,i,3-a-b-i) for a in range(4) for b in range(4-a)
           for i in range(4-a-b)]
hits = defaultdict(list)
totals = Counter()

def compatible(parts, n3, n4):
    # Each part has a list of individual upper bounds on m and an
    # upper bound on sum(m). Permitting m>=3,4,5 rather than equality
    # is a relaxation; infeasibility still excludes the obstruction.
    states = {(0,0)}
    for bounds, cap in parts:
        bounds = sorted(bounds)
        k = len(bounds)
        choices = []
        for u in range(min(n3,k)+1):
            for v in range(min(n4,k-u)+1):
                req = [3]*u+[4]*v+[5]*(k-u-v)
                if sum(req) <= cap and all(l <= h for l,h in zip(req,bounds)):
                    choices.append((u,v))
        states = {(x+u,y+v) for x,y in states for u,v in choices if x+u<=n3 and y+v<=n4}
        if not states:
            return False
    return (n3,n4) in states

for cols in cwr(columns, 5):
    A,B,I,T = map(sum,zip(*cols))
    if A>B or T>2:
        continue  # arc reversal exchanges A and B
    if I == 0 and A>0:
        kind = "cut"
    elif I == T+1 and sum(i>0 for a,b,i,t in cols)==1:
        kind = "Hall"
    else:
        continue
    totals[kind] += 1
    capA = comb(A,2)-sum(comb(a,2) for a,b,i,t in cols)+A*T-sum(a*t for a,b,i,t in cols)
    capB = comb(B,2)-sum(comb(b,2) for a,b,i,t in cols)+B*T-sum(b*t for a,b,i,t in cols)
    ba = [min(6,A-a+T-t) for a,b,i,t in cols for _ in range(a)]
    bb = [min(6,B-b+T-t) for a,b,i,t in cols for _ in range(b)]
    bi = [min(6,A-a+T-t,B-b+T-t) for a,b,i,t in cols for _ in range(i)]
    parts = [(ba,capA),(bb,capB),(bi,sum(bi)),([6]*T,6*T)]
    for _,n3,n4 in new:
        if compatible(parts,n3,n4):
            hits[kind,n3,n4].append((A,B,I,T,cols,capA,capB))
print("canonical allocations before bounds:", dict(totals))
for kind in ("Hall","cut"):
    for _,n3,n4 in new:
        cases = hits[kind,n3,n4]
        print(kind,(n3,n4),"survivors by (A,B,I,T):", sorted(Counter(z[:4] for z in cases).items()))
        if len(cases)<=35:
            for A,B,I,T,cols,ca,cb in cases:
                print(" ", "".join("".join(map(str,col))+" " for col in cols), "caps",ca,cb)
```
