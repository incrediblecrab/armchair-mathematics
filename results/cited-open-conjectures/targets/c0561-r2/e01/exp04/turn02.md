```python
from math import comb
from fractions import Fraction
from collections import Counter
from time import monotonic

# First relaxation of the same word DP: discard an orbit if it alone
# shatters a (d+1)-set, but impose no holes shared by multiple orbits.
def naive_root(m, b, d):
    c = 2*m+1-b
    non, low = 0, -1
    for h in range(b+1):
        prev = max(non,low)
        newnon = prev
        for j in (0,1):
            u = m+j-h
            if min(h,b-h) + min(u,c-u) <= d:
                w = comb(b,h)*comb(c,u)
                if j:
                    newnon = max(newnon,non+w)
                else:
                    newlow = prev+w
            elif not j:
                newlow = -1
        non, low = newnon, newlow
    return max(non,low)

def root_bounds(m,b):
    # For p=h<b/2 let k=m-b. The U and L orbit dimensions are
    # k+2p and k+2p+1, respectively (capped at m). Reflection
    # h -> b-h, L <-> U gives the equal optimum on the other tail.
    # If tails touch, their endpoint letters can only be U,L, compatible.
    c,k = 2*m+1-b,m-b
    non,low = 0,-1
    wu = comb(c,k)
    for p in range((b+1)//2):
        wl = wu*(c-k-p)//(k+p+1)
        prev = max(non,low)
        nextnon = max(prev,non+wu)
        yield k+2*p, 2*nextnon
        non,low = nextnon,prev+wl
        if k+2*p+1 < m:
            yield k+2*p+1, 2*max(non,low)
        wu = wl*(b-p)//(p+1)

for m in range(2,19):
    for b in range(1,m+1):
        fast = dict(root_bounds(m,b))
        assert all(fast.get(d,0) == naive_root(m,b,d) for d in range(1,m))

started = monotonic()
tot = hard = 0
hard_by_b,hard_by_gap = Counter(),Counter()
hard_on_grid = []
peak = None
last_done = 0
grid = list(range(5,201)) + [224,256,320,384,512,768,1024]
for m in grid:
    if monotonic()-started > 210:
        print("stopped before m",m)
        break
    n = 2*m+1
    den = [1]
    for i in range(1,m):
        den.append(den[-1]*(n-i+1)//i)
    row = []
    tot += m*(m-4)
    for b in range(1,m+1):
        for d,ub in root_bounds(m,b):
            if d < 4 or ub <= den[d]:
                continue
            row.append((b,m-d))
            hard += 1
            hard_by_b[b] += 1
            hard_by_gap[m-d] += 1
            if peak is None or ub*peak[1] > peak[0]*den[d]:
                peak = ub,den[d],m,b,d
    if row:
        hard_on_grid.append((m,tuple(row)))
    if m in (5,6,7,8,9,10,12,16,20,24,32,48,64,96,128,160,200) or m > 200:
        print("m",m,"root-unsettled (b,m-d):",row,flush=True)
    last_done = m

print("grid: all m=5..min(200,last_done), then listed larger m; last_done",last_done)
print("slices total, certified by root, need holes:",tot,tot-hard,hard)
print("unsettled b counts:",sorted(hard_by_b.items()))
print("unsettled m-d counts:",sorted(hard_by_gap.items()))
print("largest relaxed excess ratio:",Fraction(peak[0],peak[1]),"ub,bound,m,b,d:",peak)
if hard_on_grid:
    final_pattern = hard_on_grid[-1][1]
    different = [m for m,row in hard_on_grid if row != final_pattern]
    print("last grid m with another nonempty pattern:",max(different,default=None))
    print("m with empty pattern:",sorted(set(x for x in grid if x<=last_done)
                                        - {x for x,row in hard_on_grid}))
```
