```python
from itertools import permutations
from collections import Counter
from functools import lru_cache

# Exhaust all marked layouts for the same shortest transposition half-path.
# Items 0,1 are x,y. All items between them in either root report are marked.
def outside_orders(block, others):
    for p in permutations(sorted(others)):
        for k in range(len(p)+1):
            yield p[:k] + block + p[k:]

def layouts(a,b):
    # Name row intermediates in row order, then fresh column intermediates
    # in column order. Exchange x,y globally to put x first in the row.
    rowmid = tuple(range(2,a+1))
    row = (0,) + rowmid + (1,)
    for mid in permutations(range(2,a+b), b-1):
        fresh = tuple(z for z in mid if z not in rowmid)
        if fresh != tuple(range(a+1,a+1+len(fresh))):
            continue
        labels = set(row) | set(mid)
        for left,right in ((0,1),(1,0)):
            col = (left,) + mid + (right,)
            for r in outside_orders(row, labels-set(row)):
                for s in outside_orders(col, labels-set(col)):
                    yield r,s

def transpose(r):
    return tuple(1-z if z<2 else z for z in r)

def analyze(root):
    starts = [min(r.index(0),r.index(1)) for r in root]
    target = tuple(map(transpose,root))
    pos = tuple({z:k for k,z in enumerate(r)} for r in target)
    stats = Counter()
    witness = {}
    @lru_cache(None)
    def edges(R):
        ans = []
        for i,r in enumerate(R):
            for k,(u,v) in enumerate(zip(r,r[1:])):
                if pos[i][u] < pos[i][v]:
                    continue
                assert min(u,v) < 2
                cut = tuple(min(s.index(u),s.index(v)) for s in R)
                U = set(R[0][:cut[0]]) | set(R[1][:cut[1]])
                # In each report the unmarked portion above the pair is
                # fixed by the earlier endpoint, or by the start of the
                # whole interval if that endpoint is inside the interval.
                key = tuple(min(j,start) for j,start in zip(cut,starts))
                parity = (i-len(U)) % 2
                purexy = False
                if {u,v} == {0,1}:
                    s = R[1-i]
                    lo,hi = sorted((s.index(0),s.index(1)))
                    assert starts[1-i] <= lo <= hi
                    # No unmarked item can be between 0 and 1 here.
                    # If none of these marked items survives U, the next
                    # picker takes the other endpoint in both executions.
                    purexy = not (set(s[lo+1:hi])-U)
                r2 = r[:k]+(v,u)+r[k+2:]
                Q = (r2,R[1]) if i==0 else (R[0],r2)
                ans.append((Q,(i,k),key,parity,purexy))
        return ans
    def dfs(R,word,assignment,pok,xok):
        if R == target:
            stats['raw'] += 1
            if pok:
                stats['parity'] += 1
            if xok:
                stats['cross_nonpure'] += 1
            if pok and xok:
                stats['both'] += 1
                if not witness:
                    witness.update(root=root,word=word,parities=assignment)
            return
        for Q,step,key,par,pure in edges(R):
            p2 = pok and assignment.get(key,par)==par
            nxt = assignment
            if p2 and key not in assignment:
                nxt = dict(assignment)
                nxt[key] = par
            dfs(Q,word+(step,),nxt,p2,xok and not pure)
    dfs(root,(),{},True,True)
    return stats,witness

for a,b in ((2,2),(2,3),(3,2)):
    totals = Counter()
    first = None
    goodlayouts = 0
    roots = list(layouts(a,b))
    assert len(roots)==len(set(roots))
    for root in roots:
        stats,w = analyze(root)
        assert stats['raw'] == (80 if a==b else 672)
        totals.update(stats)
        if w:
            goodlayouts += 1
            first = first or w
    print((a,b),"marked layouts",len(roots),"half-paths",dict(totals),
          "layouts passing both",goodlayouts,"first survivor",first,flush=True)
```
