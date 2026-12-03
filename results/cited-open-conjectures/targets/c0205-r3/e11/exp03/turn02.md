```python
from itertools import combinations, product
from functools import lru_cache

# Independent of SAT and of both first-interface normal forms.
# A local cut sees only (a,b) = counts of A,B tails in U and
# (c,d) = counts of A,B heads in W on the next layer.
def rectangle(x,y):
    return sum(1 << (4*i+j) for i in range(x) for j in range(y))

@lru_cache(None)
def blocks(q,heavy):
    margins = [z for z in product(range(q+1),repeat=4) if sum(z)==q]
    idx = {z:i for i,z in enumerate(margins)}
    out = []
    for cells in combinations(range(16),q+4 if heavy else q):
        m = sum(1<<p for p in cells)
        r = tuple(((m>>(4*i))&15).bit_count()-int(heavy) for i in range(4))
        c = tuple((m&(0x1111<<j)).bit_count()-int(heavy) for j in range(4))
        if r in idx and c in idx:
            out.append((m,idx[r],idx[c]))
    return len(margins),out

@lru_cache(None)
def relation(q,kind,x,y):
    # Return column-margin possibilities indexed by row margin.
    n,choices = blocks(q,kind in ('H0','H1'))
    rect = rectangle(x,y)
    ans = [0]*n
    for m,i,j in choices:
        inter = m & rect
        if kind=='holes':
            ok = inter==rect
        elif kind=='H1':
            ok = inter.bit_count()==1
        else:
            ok = inter==0
        if ok:
            ans[i] |= 1<<j
    return tuple(ans)

@lru_cache(None)
def local(q,a,b,c,d,t):
    # AA and BB each lack q entries; AB has q entries; BA has 4+q.
    # Matching the four marginal vectors is sufficient to glue the
    # blocks, since they occupy disjoint cells. BA margins are stored
    # minus one, the baseline excess of B outdegree and A indegree.
    aa = relation(q,'holes',a,c)
    bb = relation(q,'holes',b,d)
    ab = relation(q,'AB',a,d)
    ba = relation(q,'H'+str(t),b,c)
    return any(ab[ra]&bb[rb] and aa[ra]&ba[rb]
               for ra in range(len(aa)) for rb in range(len(bb)))

def elementary(q,a,b,c,d,t):
    if t and not b*c:
        return False
    if (a+b and c+d>4) or (c+d and a+b>4):
        return False
    if (b>t and c+d>3) or (c>t and a+b>3):
        return False
    # The a*c forced AA holes require distinct AB entries in U rows.
    # The b*d forced BB holes require AB entries in W columns. Those
    # two sets of AB entries cannot overlap, since AB cannot cross.
    if a*c+b*d>q or q>16-a*d:
        return False
    if b*(1+d)+c*(1+a)-t>4+q or 4+q>16-b*c+t:
        return False
    return True

profiles = []
for a,b,c,d in product(range(5),repeat=4):
    s = 8-a-b-c-d
    if a+c<=4 and b+d<=4 and 0<=s<=3:
        profiles.append((a,b,c,d,s))
N = len(profiles)
print("layer profiles by separator size:",
      [sum(z[-1]==s for z in profiles) for s in range(4)],flush=True)

# For each ordered pair of layer profiles, bit 0 allows no crossing;
# bit 1 allows exactly one crossing, necessarily BA. No shore-size
# bounds or strong-connectivity assumptions are needed in the exact test.
tables = {}
for q in (1,2,3):
    exact = {}
    cheap = {}
    for a,b,c,d in product(range(5),repeat=4):
        key = (a,b,c,d)
        exact[key] = sum((1<<t) for t in (0,1) if local(q,*key,t))
        cheap[key] = sum((1<<t) for t in (0,1) if elementary(q,*key,t))
        assert not exact[key] & ~cheap[key], (q,key)
    print("q",q,"exact local count quadruples, zero/one crossing:",
          [sum(bool(v&(1<<t)) for v in exact.values()) for t in (0,1)],flush=True)
    for name,dct in [('exact',exact),('elementary',cheap)]:
        tables[name,q] = [[dct[x[:2]+y[2:4]] for y in profiles] for x in profiles]

# A cycle of compatible local transitions is sufficient: choose any
# single labeled (U,S,W) partition realizing each layer profile. Row
# labels and column labels of each interface can independently be
# permuted within A and B to realize its prescribed U rows and W columns.
for name in ('elementary','exact'):
    T0,T1,T2 = (tables[name,q] for q in (1,2,3))
    count = [[0]*4 for _ in range(3)]
    for i,x in enumerate(profiles):
        for j,y in enumerate(profiles):
            s = x[4]+y[4]
            f = T0[i][j]
            if s>3 or not f:
                continue
            for k,z in enumerate(profiles):
                total = s+z[4]
                if total>3:
                    continue
                g,h = T1[j][k],T2[k][i]
                if f&2 and g&1 and h&1:
                    count[0][total] += 1
                if f&1 and g&2 and h&1:
                    count[1][total] += 1
                if f&1 and g&1 and h&2:
                    count[2][total] += 1
    print(name,"global single-heavy-crossing profile counts; rows q=1,2,3; columns |S|=0,1,2,3:",
          count,flush=True)
```
