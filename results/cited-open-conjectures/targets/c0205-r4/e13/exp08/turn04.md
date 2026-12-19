```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

B = tuple(x | 1<<i for i,x in enumerate((164,305,168,338,329,196,148,38,11)))
I = range(9)
F = 511
pc = int.bit_count
BT = tuple(sum(((x>>j)&1)<<i for i,x in enumerate(B)) for j in I)
U = tuple(B[i] for i in I if i not in (1,3,4))
Vt = tuple(BT[j] for j in I if j not in (2,5,7))
def tr(A,n):
    return tuple(sum(((x>>j)&1)<<i for i,x in enumerate(A)) for j in range(n))
V = tr(Vt,9)
du = tuple(map(pc,tr(U,9)))
dv = tuple(map(pc,V))
def subs(m,k):
    if 0 <= k <= pc(m):
        for z in combinations([i for i in I if m>>i&1],k):
            yield sum(1<<i for i in z)

# In this surviving splice all 6 fixed rows and all 6 fixed columns are low.
# Enumerate their possible unmatched columns and rows, without using C yet.
def leftover(A,available):
    used = {0}
    for x in A:
        used = {s | h for s in used for h in subs(x & available & ~s,1)}
    return {available ^ s for s in used}

@lru_cache(None)
def tables(rows,cols):
    if sum(rows)!=sum(cols) or (rows and rows[0]>len(cols)):
        return 0
    if not rows:
        return int(not cols)
    by = Counter()
    for z in combinations(range(len(cols)),rows[0]):
        cc = list(cols)
        for j in z:
            cc[j] -= 1
        by[tuple(sorted(filter(None,cc),reverse=True))] += 1
    return sum(n*tables(rows[1:],cc) for cc,n in by.items())

def sig(a):
    return tuple(sorted(filter(None,a),reverse=True))

counts = Counter()
example = None
for L in subs(F,2):
    H = F^L
    free_col = leftover(U,H)
    ul = sum(pc(x&L) for x in U)
    for K in subs(F,1):
        G = F^K
        free_pair = leftover(Vt,G)
        i0 = K.bit_length()-1
        vl = dv[i0]
        t = 5-ul-vl
        if not 0<=t<=2:
            continue
        r = [5-int(bool(K>>i&1))-dv[i] for i in I]
        if min(r)<0:
            continue
        for eb in subs(H,1):
            c = [5-int(bool(L>>j&1))+int(bool(eb>>j&1))-du[j] for j in I]
            if min(c)<0:
                continue
            label_all = label_match = 0
            j1,j2 = (j for j in I if L>>j&1)
            for E in subs(L,t):
                # The low bottom row has low-column part E and high-column part X.
                # Y1,Y2 are the high-row parts of the two low left columns.
                xs,ys = Counter(),Counter()
                for X in subs(H,r[i0]-t):
                    cs = [c[j]-((X>>j)&1) for j in I if H>>j&1]
                    if min(cs)>=0:
                        xs[sig(cs),any(h&X for h in free_col)] += 1
                if not xs:
                    continue
                active = sum(1<<i for i in I if G>>i&1 and r[i])
                for Y1 in subs(active,c[j1]-((E>>j1)&1)):
                    for Y2 in subs(active,c[j2]-((E>>j2)&1)):
                        rs = [r[i]-((Y1>>i)&1)-((Y2>>i)&1) for i in I if G>>i&1]
                        if min(rs)<0:
                            continue
                        ok = any(pc(p & (Y1|Y2))==2 and p&Y1 and p&Y2 for p in free_pair)
                        ys[sig(rs),ok] += 1
                for (rs,ym),ny in ys.items():
                    for (cs,xm),nx in xs.items():
                        w = nx*ny*tables(rs,cs)
                        label_all += w
                        if xm and ym:
                            label_match += w
                            if w and example is None:
                                example=(L,K,eb,rs,cs)
            if label_all:
                counts["degree labels"] += 1
                counts["degree completions"] += label_all
            if label_all and free_col and free_pair:
                counts["half-matching labels"] += 1
                counts["half-matching completions"] += label_all
            if label_match:
                counts["joint mixed labels"] += 1
                counts["joint mixed completions"] += label_match
                # Every matched edge is mixed; all 13 HH entries survive
                # contraction. Count the largest possible heavy forest.
                nr = sum(bool(G>>i&1) and r[i]>0 for i in I)
                nc = sum(bool(H>>j&1) and c[j]>0 for j in I)
                counts["joint completions",nr,nc] += label_match
                assert nr+nc-1 < 13
print("fixed U column degrees:",du,"fixed V row degrees:",dv)
print("remaining labeled deletion pair (1,3,4); (2,5,7):",list(counts.items()))
print("first matching-feasible label (low-left mask, low-bottom mask, degree-six bit, HH positive margins):",example)
```
