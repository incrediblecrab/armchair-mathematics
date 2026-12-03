```python
from itertools import product, permutations, combinations
from collections import Counter
from math import gcd

# Finite exceptions to the full-interval argument for nonparallel strands.
# Use actual combinations of distinct indices here, independently of the
# interval formula. Only (t mod m, u*t mod h) matters.
for m,g in ((4,2),(6,2),(10,2)):
    h = m//g
    pat = {2:(1,1,1,1), 3:(0,2,2,2), 5:(2,2,2,4)}[h]
    ts = {g*a:{sum(J)%m for J in combinations(range(1,m),g*a)}
          for a in set(pat)}
    best = Counter()
    for tail in product(range(h),repeat=3):
        if gcd(h,*tail) != 1:
            continue
        u = (0,)+tail
        largest = 0
        for a in sorted(set(permutations(pat))):
            S = {(0,0)}
            for ai,v in zip(a,u):
                S = {((x+t)%m,(y+v*t)%h) for x,y in S for t in ts[g*ai]}
            largest = max(largest,len(S))
            if largest == m*h:
                break
        best[largest] += 1
    assert set(best) == {m*h}
    print("nonparallel finite kernel (m,g,h) =", (m,g,h),
          "max support size -> ordered triples:",dict(best))

# Parallel reduction for m>=8: let L=floor((m-1)/2). Use L copies of
# each height mod m. An m-term zero sum gives even strand counts by
# doubling. Lemma 2.5, with k=4L-m+1, forces two residues to account
# for at least 2k>3L terms if there is no such sum. Three identical
# residues already give an m-term zero sum. Hence survivors have two
# pairs. A nonunit gap of order t can use t terms from one pair and
# m-t from the other. The remaining candidates are generated below.
def reduced_candidates(m):
    n = 2*m
    for mate in (1,2,3):
        for u in range(1,m):
            if gcd(m,u)!=1:
                continue
            r = [0]+[0 if i==mate else u for i in (1,2,3)]
            choices = [[v for v in (r[i],r[i]+m) if v%2 == (i>=2)]
                       for i in (1,2,3)]
            for tail in product(*choices):
                yield (0,)+tail, (0,mate), tuple(i for i in (1,2,3) if i!=mate)

def rowforms(H,m):
    n = 2*m
    forms = [(0,1),(m,1)]+([(m,2)] if m%2 else [])
    good = []
    for a,b in forms:
        z = sorted((a*x+b*y)%n for x,y in zip((0,1,0,1),H))
        if z[1]==0 and z[2]==z[3] and gcd(n,z[2])==1:
            good.append((a,b))
    return good

def small_parallel(m):
    n = 2*m
    K = []
    for k in product(range(m),repeat=4):
        if sum(k)==n and len({j%2 for j in k})==1:
            assert 1+sum(j*(m-1-j) for j in k)>=m
            K.append(k)
    survivors = set()
    for B,C,E in product(range(0,n,2),range(1,n,2),range(1,n,2)):
        H = (0,B,C,E)
        if all(sum(j*y for j,y in zip(k,H))%n for k in K):
            survivors.add(H)
    return survivors

agg = Counter()
for m in range(4,129):
    if all(m%i for i in range(2,m)):
        continue
    n,L = 2*m,(m-1)//2
    if m>=8:
        k = 4*L-m+1
        assert m<2*k<2*m and 2*k>3*L and 3*L>=m
        for u in range(1,m):
            if gcd(u,m)>1:
                t = m//gcd(u,m)
                assert max(t,m-t)<=2*L
    cand, passing = 0,set()
    for H,P,Q in reduced_candidates(m):
        cand += 1
        # The total count from pair Q must be m: it is 0 mod m and
        # strictly between 0 and 2m. All four counts have equal parity.
        # For even m only their parity matters in each lifted pair,
        # since the two heights differ by a multiple of m.
        hit = False
        if m%2==0:
            for j in (1,2):
                k = [0]*4
                for a,b in (P,Q):
                    k[a],k[b] = j,m-j
                assert 1+sum(t*(m-1-t) for t in k)>=m
                hit |= sum(t*y for t,y in zip(k,H))%n==0
        assert (not hit)==bool(rowforms(H,m))
        if not hit:
            passing.add(H)
    if m in (4,6):
        assert small_parallel(m)==passing
    phi = sum(gcd(i,n)==1 for i in range(n))
    assert len(passing)==(3 if m%2 else 2)*phi
    agg.update(dict(parameters=1,normalized_height_triples=m**3,
                    paired_unit_gap_candidates=cand,two_row_survivors=len(passing)))
    if m in (4,6,9,64,125,128):
        print("parallel m =",m, "all / reduced / surviving height triples =",
              m**3,cand,len(passing))
print("parallel aggregate:",dict(agg))
```
