```python
from itertools import combinations
from math import comb

# Any mark in an obstruction is within two bits of 0 or the all-ones
# vector, after pinning an even mark if there is one. Test all such marks.
def search4(r, pinned):
    n = 7 if r%8 == 0 else 8
    T = r + (4 if n == 7 else 5)
    full = (1<<r)-1
    small = {0} | {1<<i for i in range(r)} | {
        (1<<i)|(1<<j) for i,j in combinations(range(r),2)}
    vs = sorted(small | {full^v for v in small})
    safe = [[[not (w <= r-abs(T-r-l) and (T-l-w)%2 == 0
                   and (-a-(T-l-w)//2)%4 <= w)
              for w in range(r+1)] for a in range(4)] for l in range(n+1)]
    C = [(a,v) for a in range(4) for v in vs
         if (pinned or v.bit_count()%2) and safe[1][a][v.bit_count()]
         and (not pinned or safe[2][a][v.bit_count()])]
    nodes = [0]*(n+1)
    def walk(C, subs, p, cuts):
        nodes[p] += 1
        if p == n: return
        for i,(a,v) in enumerate(C):
            if (v>>1)&~v&~cuts: continue
            plus = [(l+1,(b+a)%4,u^v) for l,b,u in subs]
            nc = [(b,u) for b,u in C[i:] if all(
                safe[l+1][(b+c)%4][(u^z).bit_count()] for l,c,z in plus)]
            walk(nc,subs+plus,p+1,cuts|(v^(v>>1)))
    walk(C,[(0,0,0),(1,0,0)] if pinned else [(0,0,0)],int(pinned),0)
    print("q4",r,"pinned" if pinned else "odd","prefix counts",nodes,flush=True)

for r in (7,8,15,16,23,24):
    for pin in (False,True): search4(r,pin)

# In larger ranks compress to 23 or 24, retaining all exceptional
# coordinates (at most 2n). Verify the equivalence on either weight branch;
# beyond these ranks every increment by 8 preserves these tests identically.
for rb,n,delta in [(23,8,5),(24,7,4)]:
    def good(r,l,a,w):
        t=r+delta-l-w
        return t>=0 and t%2==0 and t//2<=r-w and (-a-t//2)%4<=w
    checks=0
    for l in range(n+1):
        for a in range(4):
            for s in range(2*l+1):
                for high in (0,1):
                    for step in (1,2,10,100):
                        rr=rb+8*step
                        assert good(rb,l,a,rb-s if high else s)==good(
                            rr,l,a,rr-s if high else s)
                        checks+=1
    print("rank compression sample identity checks",rb,checks,flush=True)

# For q=8 pre-screen ALL multiplicity partitions into <=5 types and ALL
# heights, irrespective of binary vectors. The x=2y branches need only
# cyclic subset sums in C_q. Save a count of the survivors, not witnesses.
from itertools import product
from collections import Counter
def partitions(total, top, k):
    if not total:
        yield ()
    elif k:
        for i in range(min(total,top),0,-1):
            for tail in partitions(total-i,i,k-1):
                yield (i,)+tail
q=8
stats=Counter()
for mult in partitions(2*q-1,2*q-1,5):
    j=len(mult)
    for h in product(range(q),repeat=j):
        if any(mult[i]==mult[i-1] and h[i]<h[i-1] for i in range(1,j)):
            continue
        stats[j,0]+=1
        bits=1
        for c,a in zip(mult,h):
            d=(2*a-1)%q
            for _ in range(c//2):
                bits |= ((bits<<d)|(bits>>(q-d)))&255
            if bits&(1<<(q//2)):break
        else:stats[j,1]+=1
print("q8 height/multiplicity profiles (tested, surviving pair-only test)",
      [(j,stats[j,0],stats[j,1]) for j in range(1,6)])
```
