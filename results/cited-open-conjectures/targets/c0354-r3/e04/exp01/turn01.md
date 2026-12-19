```python
from math import comb
from fractions import Fraction
from collections import Counter

def cutoff(f, degree):
    # Nonnegative forward differences at M certify f(M+x)>=0 for every integer x>=0.
    def differences(m):
        row = [f(m+i) for i in range(degree+1)]
        out = []
        while row:
            out.append(row[0])
            row = [b-a for a,b in zip(row,row[1:])]
        return out
    lo, hi = 0, 1
    while min(differences(hi)) < 0:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if min(differences(mid)) >= 0:
            hi = mid
        else:
            lo = mid
    return hi, differences(hi)

for H in (8,10):
    s = H//2
    words = []
    for u in range(1<<H):
        pref = [(u & ((1<<j)-1)).bit_count() for j in range(H+1)]
        words.append((pref[-1],max(2*c-j for j,c in enumerate(pref))))
    N = []
    for d in range(s+1):
        for a in range(d+1):
            b = d-a
            valid = [u for u,(k,mx) in enumerate(words)
                     if mx >= max(2*a,2*k-H+2*b)]
            # Reflection at the required height, summed over word endpoints.
            count = 2*sum(comb(H,i) for i in range(s-d)) + comb(H,s-d)
            assert len(valid) == count
            if d == s:
                assert valid == [(1<<(2*a))-1]
        N.append(count)
    coarse = lambda m: comb(m+H,s) - (1<<H)*sum(comb(2*m,d) for d in range(s))
    exactW = lambda z: sum(N[d]*comb(z,d) for d in range(s))
    sharp = lambda m: comb(m+H,s) - exactW(2*m)
    C, cert = cutoff(coarse,s)
    D, cert2 = cutoff(sharp,s)
    print("H, word counts by a+b:",H,N)
    print("coarse cutoff and differences:",C,cert)
    print("sharper cutoff and differences:",D,cert2)
    I = [[sum(comb(t+2*i,j) for j in range(i+1)) for i in range(s+1)]
         for t in range(D)]
    W = [exactW(z) for z in range(2*D)]
    survivors = []
    for q in range(1,D):
        for p in range(1,q+1):
            sizes = [I[p][i]*I[q][s-i] for i in range(s+1)]
            P, P2 = sorted(sizes,reverse=True)[:2]
            if W[p+q] > P:
                survivors.append((Fraction(P-P2,P),p,q,P,P2,W[p+q],
                                  tuple(p+2*i for i,x in enumerate(sizes) if x==P)))
    hard = sorted(r for r in survivors if r[1]>=2)
    print("survivors including one-block-known p=1:",len(survivors),
          "with p>=2:",len(hard),"largest q:",max((r[2] for r in hard),default=None))
    print("closest product splits (relative gap,p,q,P,runner-up,W,best m):",hard[:12])
    print("largest W/P:",max(hard,key=lambda r:Fraction(r[5],r[3]),default=None))
```

