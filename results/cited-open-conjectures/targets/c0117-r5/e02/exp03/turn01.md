```python
from math import factorial, prod
from fractions import Fraction
from collections import defaultdict, Counter

P = {
    7: [0,1,428,2332,1821,421,36,1],
    8: [0,1,1429,14337,17557,6105,841,49,1],
    9: [0,1,4861,89497,167449,83029,16465,1513,64,1],
    10: [0,1,16795,569794,1604098,1100902,296326,38281,2521,81,1],
    11: [0,1,58785,3704504,15555398,14516426,5122877,874886,79861,3961,100,1],
}
assert all(sum(row) == factorial(s) for s, row in P.items())

cases = []
needed = defaultdict(set)
for m in range(8, 12):
    for e in range(-2, 3):
        n = (m-1)**2 + e
        lo, hi = (11*n+19)//20, 3*n//4
        cases.append((m,n,lo,hi))
        for t in range(lo, hi+1):
            for s, short in [(n,m), (n+1,m-1)]:
                for j in range(1, short+1):
                    k = m+t-j
                    if 1 <= k <= s:
                        needed[s-k].add((s,k))

# Also check the same hook calculation against all five printed short rows.
for s in P:
    for k in range(1,s+1):
        needed[s-k].add((s,k))
limit = max(needed)
assert limit <= 45
fac = [factorial(j) for j in range(104)]
A = defaultdict(int)
dims = {(): 1}
for i in range(limit+1):
    assert sum(f*f for f in dims.values()) == fac[i]
    queries = [(s,k,[fac[s]//fac[k+r] for r in range(i+1)])
               for s,k in needed[i]]
    for mu, f in dims.items():
        r = len(mu)
        width = mu[0] if mu else 0
        shifts = tuple(j-v for j,v in enumerate(mu, 1))
        for s,k,scale in queries:
            if k < width:
                continue
            # Hook formula for (k,mu): f^mu * s!/(i! (k+r)!) * prod_j(k+j-mu_j).
            g, rem = divmod(f*scale[r]*prod(k+u for u in shifts), fac[i])
            assert rem == 0
            A[s,k] += g*g
    if i < limit:
        nxt = defaultdict(int)
        for mu, f in dims.items():
            for j,v in enumerate(mu):
                if j == 0 or mu[j-1] > v:
                    nxt[mu[:j]+(v+1,)+mu[j+1:]] += f
            nxt[mu+(1,)] += f
        dims = nxt
assert all(A[s,k] == P[s][k] for s in P for k in range(1,s+1))

records = []
centers = defaultdict(list)
for m,n,lo,hi in cases:
    winners = []
    for t in range(lo,hi+1):
        a,b = A[n,t], (m-1)**2*A[n,t+1]
        p,q = abs(a-b), a+b
        if not winners or p*bq < bp*q:
            bp,bq,winners = p,q,[t]
        elif p*bq == bp*q:
            winners.append(t)
    centers[m].append(tuple(winners))
    for t in sorted({v for w in winners for v in (w-1,w,w+1) if lo <= v <= hi}):
        d = m+t
        right = [P[m][j]*A[n,d-j] for j in range(m,0,-1)]
        left = [P[m-1][j]*A[n+1,d-j] for j in range(m-1,0,-1)]
        R,L = sum(right),sum(left)
        R2,L2 = sum(right[:2]),sum(left[:2])
        records.append(dict(m=m,n=n,t=t,d=d,R=R,L=L,D=L-R,R2=R2,L2=L2,
                            S=L2-R2,E=(L-L2)-(R-R2),
                            first=left[0]-right[0],second=left[1]-right[1],
                            rel=Fraction(L-R,R),toprel=Fraction(L2-R2,R2)))
print("Minimizing t, in order e=-2,-1,0,1,2:", dict(centers))
print("Tested degrees:", len(records), "maximum enumerated defect:", limit)
for key in ("first","second","S","E","D"):
    print(key,"sign counts:",dict(Counter((z[key]>0)-(z[key]<0) for z in records)))
for m in range(8,12):
    g = [z for z in records if z["m"] == m]
    print("m, count, floors of 10^6 * minimum relative top-two and full surplus:",
          m,len(g),*(int(10**6*min(z[key] for z in g)) for key in ("toprel","rel")))
for key in ("D","rel"):
    z = min(records,key=lambda z:z[key])
    print("Minimum",key,{k:z[k] for k in ("m","n","t","d","L2","R2","L","R","D","E")})
for z in records:
    if z["D"] < 0:
        print("COUNTEREXAMPLE:", {k:z[k] for k in ("m","n","d","L","R","D")})
```
