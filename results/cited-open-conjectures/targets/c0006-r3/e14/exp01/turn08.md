```python
from itertools import combinations, product
from math import comb
from hashlib import sha256

def target_counts(n, blue):
    rc = bc = 0
    for a,b,c,d,e,f in combinations(range(n),6):
        rc += all(p not in blue for p in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        bc += all(p in blue for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    return rc, bc

# Independently check the mixed-peel implications used in the two largest
# refutations. Every forbidden witness uses exactly six vertices.
pairs = list(combinations(range(6),2))
def peel(cells,outer,t):
    # outer t=0: minimum left endpoint per column; inner t=0:
    # minimum right endpoint per row. Both reverse direction at t=1.
    col = (not (t%2)) if outer else bool(t%2)
    maximum = (not col) if outer else col
    keys = {}
    for p in cells:
        k = p[int(col)]
        if k not in keys or (p>keys[k] if maximum else p<keys[k]):
            keys[k] = p
    return cells-set(keys.values())

def check_chains(cells,o,h,expected):
    if o+h == 3:
        assert bool(peel(cells,True,o)) == expected
        return
    check_chains(peel(cells,True,o),o+1,h,expected)
    check_chains(peel(cells,False,h),o,h+1,expected)

arcs = {(u,v):[(u+i)%6 for i in range(1,(v-u)%6)]
        for u in range(6) for v in range(6) if u!=v}
def edge(u,v):
    return min(u,v),max(u,v)

red_total = blue_total = 0
for mask in range(1<<15):
    blue = {p for j,p in enumerate(pairs) if mask>>j&1}
    rc,bc = target_counts(6,blue)
    red_total += rc
    blue_total += bc
    check_chains(blue,0,0,bool(bc))
    paths = {(u,v) for (u,v),arc in arcs.items()
             if any(all(edge(i,j) not in blue for i,j in ((u,x),(x,y),(y,v)))
                    for x,y in combinations(arc,2))}
    assert any((v,u) in paths for u,v in paths) == bool(rc)
print("six-vertex encodings: checked",1<<15,"colourings and",8*(1<<15),
      "mixed schedules; red and blue witness totals",red_total,blue_total)

# Matching lower bound from the supplied cap construction; zero-based.
# 0..4 and 24..26 are clique caps, 5..23 is the banded middle.
def lower_blue(i,j):
    if j<5 or i>=24: return True
    if 5<=i and j<24: return j-i<5
    if i<5 and j<24: return i in (1,3) and j in (5,6,7)
    if i>=5: return i >= (20 if j==25 else 23)
    return i in (0,2,4) and j in (24,26)

blue = {p for p in combinations(range(27),2) if lower_blue(*p)}
rc,bc = target_counts(27,blue)
print("27-vertex lower colouring:",len(blue),"blue edges;",comb(27,6),
      "six-subsets; red MC6 =",rc,"blue AP6 =",bc)
assert (len(blue),rc,bc)==(97,0,0)
```
