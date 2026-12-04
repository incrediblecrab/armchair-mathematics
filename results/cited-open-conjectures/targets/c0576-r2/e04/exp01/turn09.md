```python
from itertools import combinations
from collections import Counter
from math import comb

# Independent exhaustive overload check without SAT or LP. Keep only
# positive-cost indices A; S is the subset of cost four. Dropping indices
# preserves both necessary inequalities below, so it suffices to enumerate
# inclusion-minimal overloads, with cost |A|+3|S|.
P = tuple(range(1,16))
def mask(xs):
    return sum(1 << (x-1) for x in xs)
lines = [mask((i,j,k)) for i,j,k in combinations(P,3) if i^j^k == 0]
quads = [mask((i,j,k,l)) for i,j,k,l in combinations(P,4) if i^j^k^l == 0]
assert (len(lines),len(quads)) == (35,105)

# table[m][j] marks circuits containing at least j indices of m.
def hits(circuits,k):
    allrows = (1<<len(circuits))-1
    incident = [sum(1<<j for j,C in enumerate(circuits) if C>>i & 1)
                for i in range(15)]
    table = [(allrows,)+(0,)*k]
    for m in range(1,1<<15):
        b = m & -m
        old = table[m^b]
        col = incident[b.bit_length()-1]
        table.append((allrows,)+tuple(old[j] | (old[j-1]&col) for j in range(1,k+1)))
    return table

L,Q = hits(lines,3),hits(quads,4)
for h in range(9):
    target = comb(h,3)+1
    a = h+2
    tested = central = both = 0
    survivors = Counter()
    reps = {}
    for s in range(min(15,(target+3)//4)+1):
        u = max(0,target-4*s)
        if s+u>15 or (s and h<5) or (u and h<3): continue
        # Central heights are >=2 at unit costs and 3 at doubles of cost
        # four. At h=3 a unit must have height 3, since b<=h.
        c = 3 if h==3 else 2
        # At h=4 two active indices cannot include a height 3, since
        # any pair belongs to a central triple of total height <=h.
        # At h=5 a marked index similarly forces all units to height 2.
        # Such units require an exterior lift of height 4, not merely 3.
        b = 4 if (h==4 and u>=2) or (h==5 and s) else 3
        # For a central triple through a rank-two flat U, [U,T] gives
        # sum(c_i)<=h. For a 4-circuit of fully active indices, select
        # one exterior lift per index. The four lifts either form a
        # 4-circuit, or form a 5-circuit together with T. Their common
        # kernel has rank <=2 (height zero); each point outside it misses
        # at least two circuit members. Hence sum(b_i)<=max(2a,3a-h).
        badlin = [(j,k) for j in range(4) for k in range(min(j,s)+1)
                  if c*j+(3-c)*k>h]
        badq = next((k for k in range(5) if 4*b+(5-b)*k>max(2*a,3*a-h)),None)
        for S in combinations(P,s):
            sm = mask(S)
            outside = tuple(i for i in P if i not in S)
            for U in combinations(outside,u):
                am = sm | mask(U)
                tested += 1
                if any(L[am][j]&L[sm][k] for j,k in badlin): continue
                central += 1
                if badq is not None and Q[am][4]&Q[sm][badq]: continue
                both += 1
                survivors[s,u] += 1
                reps.setdefault((s,u),(S,U))
                if h==4:
                    assert s==0 and u==5 and not L[am][3] and not Q[am][4]
                    assert U[0]^U[1]^U[2]^U[3]^U[4]==0
    print("h",h,"minimal labeled overload patterns tested",tested,
          "after central triples",central,"after both cuts",both,
          "surviving (fours,units)",dict(survivors),"first",reps)
```
