```python
from math import comb, factorial
from functools import cache
from collections import Counter
from random import Random

@cache
def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0

fac = cache(factorial)

def check_lc(seq, label):
    pos = [i for i, x in enumerate(seq) if x]
    assert not pos or pos[-1] - pos[0] + 1 == len(pos), (label, "gap")
    assert all(y*y >= x*z for x,y,z in zip(seq,seq[1:],seq[2:])), label

counts = Counter()
sectors = Counter()
closest = {}
def test(powers, loads, show=False):
    A,B,C0,D,E,F = powers
    j,k,ell,delta,h = loads
    G,Q = E+F,B+C0-j
    n = A+Q
    K,H,w,J = n-ell,n+G-h,G-delta,D+E-delta
    label = powers,loads
    gs = []
    for g in range(max(0,delta-G,-K), min(D,delta)+1):
        s = delta-g
        dg = C(D,g)*sum(C(E,s-i)*C(F,i)*C(J+i,k)
                        for i in range(max(0,s-E),min(F,s)+1))
        gs.append((g,dg))
    check_lc([dg*fac(w+g) for g,dg in gs], ("v!p_v", label))
    sm = [sum(dg*C(w+g,H-m)*C(m+g,m-K) for g,dg in gs)
          for m in range(min(n,H)+1)]
    assert any(sm), ("unexpected empty row", label)
    norm = [x*fac(H-m)*(fac(m-K) if H>=w else 1) if x else 0
            for m,x in enumerate(sm)]
    check_lc(norm, ("normalized S", label))
    check_lc(sm, ("S", label))
    eta = [C(Q,d)*sum(C(A,m-d)*sm[m]
                       for m in range(d,min(d+A+1,len(sm))))
           for d in range(min(Q,H)+1)]
    check_lc(eta, ("eta", label))
    row = [C(B,j)*sum(t*C(H-d,q) for d,t in enumerate(eta))
           for q in range(H+1)]
    check_lc(row, ("03 row",label))
    active = sum(dg>0 and any(C(w+g,H-m)*C(m+g,m-K)
                              for m in range(len(sm))) for g,dg in gs)
    sector = (K>0)-(K<0), (w>H)-(w<H)
    counts["rows"] += 1
    counts["J<0"] += J<0
    counts["J<0 and w>H"] += J<0 and w>H
    counts["at least 3 active g and 3 active eta"] += active>=3 and sum(t>0 for t in eta)>=3
    for q in range(1,H):
        L,M,R = row[q-1:q+2]
        if not (L and R):
            continue
        num,den = M*M,L*R
        sectors[sector] += 1
        counts["strict"] += num>den
        counts["equal"] += num==den
        if sector not in closest or num*closest[sector][1] < den*closest[sector][0]:
            closest[sector] = num,den,powers,loads,q
    if show:
        x = (1-ell+delta-G,j-delta+h-A-B-C0,k+ell-h-D,h-A-G,ell-B,delta-D-E)
        print("explicit example: K,H,w,active g =",K,H,w,active,
              "S =",sm,"eta =",eta,"row =",row,"q=1 center =",x,
              "q=1 determinant =",row[1]**2-row[0]*row[2])

test((2,2,2,3,3,4),(1,2,6,3,9),True)
rng = Random(310)
for powers in [(5,8,6,9,7,11),(16,21,13,13,17,44),(31,25,40,47,36,23)]:
    A,B,C0,D,E,F = powers
    G = E+F
    seen = set()
    while len(seen)<1000:
        # Draw a feasible summand first, so that even extreme offsets give nonempty rows.
        j = rng.randrange(B+1)
        Q = B+C0-j
        n = A+Q
        g,i,e = (rng.randrange(t+1) for t in (D,F,E))
        delta = g+i+e
        k = rng.randrange(D+E-delta+i+1)
        m = rng.randrange(n+1)
        K = rng.randint(-g,m)
        H = m+rng.randrange(G-delta+g+1)
        loads = (j,k,n-K,delta,n+G-H)
        if loads not in seen:
            seen.add(loads)
            test(powers,loads)
print("totals",dict(counts))
for sector in sorted(sectors):
    num,den,powers,loads,q = closest[sector]
    # Exact bounds: ratio in [u/10^6,(u+1)/10^6).
    print("sign(K),sign(w-H)",sector,"triples",sectors[sector],
          "minimum, floor(10^6 ratio)",10**6*num//den,
          "powers",powers,"loads(j,k,ell,delta,h)",loads,"q",q)
```
