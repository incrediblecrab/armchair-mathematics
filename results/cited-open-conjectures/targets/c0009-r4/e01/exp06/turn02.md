```python
from itertools import product, accumulate, combinations
from functools import lru_cache, reduce
from operator import and_, or_
from math import comb, prod
from time import monotonic

def cliques(sizes):
    rows = []
    end = 0
    for s in sizes:
        end += s
        rows.extend((1 << end) - (1 << (i+1)) for i in range(end-s, end))
    return rows

def redmax(rows, cap):
    col = [1]*len(rows)
    best = 1
    for i in reversed(range(len(rows))):
        row = 1
        bits = rows[i]
        while bits:
            bit = bits & -bits
            bits ^= bit
            j = bit.bit_length()-1
            L, H = col[j]+1, row+1
            if L > cap or H > cap:
                return cap+1
            row = max(row, L)
            col[j] = max(col[j], H)
            best = max(best, L, H)
    return best

def image(mask, rel):
    result = 0
    while mask:
        bit = mask & -mask
        mask ^= bit
        result |= rel[bit.bit_length()-1]
    return result

class Box:
    def __init__(self, items):
        relations = [item[1] for item in items]
        self.lo = tuple(map(lambda c: reduce(and_, c), zip(*relations)))
        self.hi = tuple(map(lambda c: reduce(or_, c), zip(*relations)))
        self.count = len(items)
        self.band = items[0][0]
        self.children = ()
        if len(items) > 1:
            def key(item):
                return item[0] if item[0] is not None else (100, -100)
            ends = list(map(key, items))
            dim = max((0,1), key=lambda d: len({e[d] for e in ends}))
            seq = sorted(items, key=lambda it: (key(it)[dim], key(it)[1-dim]))
            k = len(seq)//2
            self.children = (Box(seq[:k]), Box(seq[k:]))

@lru_cache(None)
def forest(p, q, b, cap):
    full = (1 << q)-1
    bands = [None] + [(l,h) for l in range(1-p,q) for h in range(l,q)]
    choices = []
    for band in bands:
        blue = []
        rows = cliques((p,q))
        for x in range(p):
            bits = sum(1 << y for y in range(q)
                       if band is not None and band[0] <= y-x <= band[1])
            bits = bits if b == 3 else full ^ bits
            blue.append(bits)
            rows[x] |= (full ^ bits) << p
        if redmax(rows, cap) <= cap:
            choices.append((band, tuple(blue)))
    choices.sort(key=lambda it: sum(map(int.bit_count, it[1])))
    groups = []
    for it in choices:
        for group in groups:
            if all(not (u & ~v) for u,v in zip(group[0][1],it[1])):
                group.append(it)
                break
        else:
            groups.append([it])
    return tuple(map(Box, groups))

def literal(sizes, bands, a, b):
    starts = (0,*accumulate(sizes))
    blocks = [range(i,j) for i,j in zip(starts,starts[1:])]
    n = starts[-1]
    red = {e for block in blocks for e in combinations(block,2)}
    for t,band in enumerate(bands):
        for x,y in product(blocks[t],blocks[t+1]):
            offset = (y-starts[t+1])-(x-starts[t])
            inside = band is not None and band[0] <= offset <= band[1]
            if inside == (b == 4):
                red.add((x,y))
    for seq in product(*blocks):
        if all(e not in red for e in zip(seq,seq[1:])):
            red.add((seq[0],seq[-1]))
    cycles = sum((s[0],s[-1]) not in red and all(e not in red for e in zip(s,s[1:]))
                 for s in combinations(range(n),b))
    counts = []
    for reverse in (False,True):
        path = [t//2 if not t%2 else a-1-t//2 for t in range(a)]
        if reverse:
            path = [a-1-t for t in path]
        edges = [tuple(sorted(e)) for e in zip(path,path[1:])]
        counts.append(sum(all((s[i],s[j]) in red for i,j in edges)
                          for s in combinations(range(n),a)))
    return (cycles,*counts)

def search(a,b,n,cap):
    start_time = monotonic()
    size_tuples = sorted((s for s in product(range(1,cap+1),repeat=b)
                          if sum(s)==n), key=lambda s:(max(s)-min(s),s))
    nodes = leaves = 0
    for sizes in size_tuples:
        starts = (0,*accumulate(sizes))
        base = cliques(sizes)
        pools = [forest(p,q,b,cap) for p,q in zip(sizes,sizes[1:])]
        def visit(boxes):
            nonlocal nodes, leaves
            nodes += 1
            reach = boxes[0].lo
            for box in boxes[1:]:
                reach = tuple(image(m,box.lo) for m in reach)
            full = (1 << sizes[-1])-1
            if sizes[0]+sizes[-1] > cap and all(m == full for m in reach):
                return None
            rows = base.copy()
            for x,m in enumerate(reach):
                rows[x] |= m << starts[-2]
            for t,box in enumerate(boxes):
                full = (1 << sizes[t+1])-1
                for x,m in enumerate(box.hi):
                    rows[starts[t]+x] |= (full ^ m) << starts[t+1]
            # Every completion contains this red graph. For singleton boxes
            # it is exactly the completed graph.
            m = redmax(rows,cap)
            if m > cap:
                return None
            d = max(range(b-1),key=lambda d:boxes[d].count)
            if boxes[d].count == 1:
                leaves += 1
                return tuple(box.band for box in boxes),m
            for child in boxes[d].children:
                found = visit(boxes[:d]+(child,)+boxes[d+1:])
                if found is not None:
                    return found
            return None
        for boxes in product(*pools):
            ans = visit(boxes)
            if ans is not None:
                bands,m = ans
                print("FOUND", (a,b,n,cap), "sizes", sizes, "bands", bands,
                      "red maximum",m,"nodes",nodes,flush=True)
                if comb(n,a) <= 1500000:
                    cert = literal(sizes,bands,a,b)
                    assert cert[0] == 0 and (m >= a or cert[1:] == (0,0))
                    print("literal (blue cycles, red identity, red reflection)",cert,flush=True)
                return True
    print("EXHAUSTED",(a,b,n,cap),"ordered size tuples",len(size_tuples),
          "bound nodes",nodes,"seconds",round(monotonic()-start_time,2),flush=True)
    return False

# Determine the actual optimum at (9,3,20), including cliques of size 9
# or 10 when testing those larger caps; try one vertex below either target.
for cap in (8,9,10):
    if search(9,3,20,cap):
        break
for a,b,n in [(9,3,19),(7,4,20),(10,3,22),(8,4,24),(11,3,25),(9,4,28)]:
    search(a,b,n,a-1)
```
