```python
from itertools import combinations
from math import comb
import numpy as np

n = 39
red = np.fromfunction(lambda i, j: abs(i-j) >= 6, (n, n), dtype=int)
toggles = {
    1:[11,35,37,39], 2:[8,9,10], 3:[9,10], 4:[7,8,9,35,37,39],
    5:[7,8,9,10,35,37,39], 6:[8,9,10,11,35,37,39], 8:[14], 9:[14],
    30:[35,36], 31:[35,38], 32:[35,37,38], 33:[35,37], 34:[35,37,39],
}
for i, js in toggles.items():
    for j in js:
        red[i-1,j-1] ^= True
        red[j-1,i-1] ^= True
up = np.triu(red, 1).astype(np.int64)
print("red edges, red MC7:", int(up.sum()), int((np.linalg.matrix_power(up,6)*up).sum()))

# Every mask is in original vertex labels, irrespective of the traversal order.
bits = [1 << i for i in range(n)]
deletions = {
    d: np.fromiter((sum(c) for c in combinations(bits,d)), dtype=np.uint64, count=comb(n,d))
    for d in range(1,5)
}

def blue_copies(order):
    neighbours = [sum(1 << j for j,y in enumerate(order) if x != y and not red[x,y])
                  for x in order]
    out = []
    def visit(lo, hi, last, take_left, path):
        if len(path) == 7:
            out.append(sum(bits[order[i]] for i in path))
            return
        need = 7-len(path)
        a,b = (lo, hi-need+1) if take_left else (lo+need-1, hi)
        if b < a:
            return
        opts = neighbours[last] & ((1 << (b+1)) - (1 << a))
        while opts:
            t = opts & -opts
            opts ^= t
            j = t.bit_length()-1
            if take_left:
                visit(j+1,hi,j,False,path+(j,))
            else:
                visit(lo,j-1,j,True,path+(j,))
    for first in range(n-6):
        visit(first+1,n-1,first,False,(first,))
    return out

rows = []
for step in (1,-1):
    for start in range(n):
        order = [(start+step*i)%n for i in range(n)]
        copies = blue_copies(order)
        if start == 0 and step == 1:
            print("original blue septuples:", [[i+1 for i in range(n) if m & bits[i]] for m in copies])
        # Filter first with a maximal collection of pairwise disjoint paths.
        packed, rest, used = [], [], 0
        for m in copies:
            if used & m:
                rest.append(m)
            else:
                packed.append(m)
                used |= m
        hits = []
        for d in range(1,5):
            if len(packed) > d:
                hits.append(0)
                continue
            live = deletions[d]
            for m in packed+rest:
                live = live[(live & np.uint64(m)) != 0]
                if not live.size:
                    break
            hits.append(int(live.size))
        rows.append((len(copies),start+1,step,*hits))

print("columns: blue_AP7, first_original_label, order_step, hitting_sets_of_sizes_1_2_3_4")
for row in sorted(rows):
    print(*row)
print("orders admitting a 35-core:", sum(r[-1]>0 for r in rows),
      "labelled (order,deletion) pairs:", sum(r[-1] for r in rows))
```
