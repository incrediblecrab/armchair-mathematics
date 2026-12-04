```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

# Thirty-seat gap: X sees A only, Y sees B only (among the flanks).
# Each has size 15. Read X clockwise from A and Y counterclockwise
# from B. Each flank neighborhood has ranks 1,2,3; the other flank
# occupies rank 1 and the eight exterior vertices occupy ranks 2,3.
# At an interior cut c the "early" X and early Y in their respective
# readings are on opposite physical wings and are red-complete.
def hole_bound(c,p,q):
    ans = 0
    for direction in (0,1):
        l,r = 0,39
        slots = [[0,0],[0,0]]
        for h in range(8):
            row = (h+direction)%2==0
            for z,pos in enumerate((40-c,31-c)):
                slots[z][row] += (l<=pos<r if row else l<pos<=r)
            if row: r-=1
            else: l+=1
        holes = sum(max(0,need-have) for ls,rs in
                    zip(slots,((q,15-q),(15-p,p)))
                    for need,have in zip(ls,rs))
        ans = max(ans,holes)
    return ans

indexpairs = list(combinations(range(8),2))
groups = {}
for ma,mb in product(range(256),repeat=2):
    out,inc = ma & ~mb & 255, mb & ~ma & 255
    if not out or not inc: continue
    es = [bool(out>>i & inc>>j & 1) for i,j in indexpairs]
    if not any(es): continue
    adjacency = [0]*8
    for ok,(i,j) in zip(es,indexpairs):
        if ok:
            adjacency[i]+=1
            adjacency[j]+=1
    key = ma.bit_count(),mb.bit_count()
    groups.setdefault(key,[]).append(([ma>>i&1 for i in range(8)],
                                      [mb>>i&1 for i in range(8)],
                                      [7-a for a in adjacency],es))
groups = {k:tuple(np.array(z,dtype=np.int16) for z in zip(*rows))
          for k,rows in groups.items()}
def profiles(low):
    caps = (8,9-low,1+low)
    return [t for t in product(*(range(k+1) for k in caps)) if sum(t)==15]

# Exterior forced red degrees depend on the complete rank sizes, not
# their placement inside the gap. A rank-2 exterior vertex misses
# ranks 2,3 on its flank-exclusive side, a rank-3 one misses rank 3.
# Store the minimum exterior deficit separately for each high pair.
summary = []
ii,jj = np.array(indexpairs).T
for (a,b),(ma,mb,ext,edges) in groups.items():
    for X,Y in product(profiles(a),profiles(b)):
        rr = ext + X[2]+Y[2] + ma*X[1]+mb*Y[1]
        debt = np.maximum(0,rr-14).sum(axis=1)
        good = edges & (rr[:,ii]<=14) & (rr[:,jj]<=14)
        val = np.where(good,debt[:,None],99).min(axis=0)
        if val.min()<=6:
            summary.append((a,b,X,Y,val))
print("exterior-feasible (low counts, X profile, Y profile):",len(summary),flush=True)

@lru_cache(None)
def wings(low,T,k,opp):
    # k vertices of this exclusive side occur early; the opposite
    # side has opp early vertices. Equal ranks form a red clique.
    # A higher early rank misses every lower late rank. This computes
    # lower bounds on EACH individual's red degree, not just edge sums.
    res = []
    for u in product(*(range(min(t,k)+1) for t in T)):
        if sum(u)!=k: continue
        w = tuple(t-i for t,i in zip(T,u))
        cost = 0
        for r,lost in enumerate((0,low,8)):
            base = T[r]+lost  # same rank minus self, plus missed flank
            cost += u[r]*max(0,base+opp+sum(w[:r])-14)
            cost += w[r]*max(0,base+sum(u[r+1:])-14)
        if cost>6: continue
        # A separated red K5,5: early ranks >=r versus late ranks
        # <=r, all opposite early vertices, AND the missed-by-early
        # flank. For early X, that flank is B (on the physical left);
        # for early Y it is A (on the physical right).
        if any(sum(u[r:])>=5 and 1+opp+sum(w[:r+1])>=5
               for r in range(3)): continue
        res.append((max(u),cost))
    # Retain exact minimum costs for each maximum early rank-class size.
    return tuple((m,min(v for j,v in res if j==m))
                 for m in sorted({j for j,v in res}))

@lru_cache(None)
def inner(a,b,X,Y,p,q):
    # One early rank class on each wing together forms a red clique.
    return min((s+t for i,s in wings(a,X,p,q) for j,t in wings(b,Y,q,p)
                if i+j<=9),default=99)

prev = now = 0
for c in range(1,17):
    m = c-1
    lines = []
    union = np.zeros(28,bool)
    prior = 0
    for p in range(m+1):
        q = 15-m+p
        if min(q+1,p)>=5 or min(q,p+1)>=5: continue
        holes = hole_bound(c,p,q)
        if holes>3: continue
        prior += 1
        best = np.full(28,999)
        for a,b,X,Y,val in summary:
            add = inner(a,b,X,Y,p,q)
            if add<=6:
                np.minimum(best,val+add,out=best)
        # Two units of deficit are already spent at A,B, while each
        # empty peeling slot reduces total available deficit by two.
        keep = best<=6-2*holes
        union |= keep
        lines.append((p,q,holes,int(keep.sum()),
                      int(best.min()) if best.min()<=6 else ">6"))
    prev += 28*prior
    now += sum(z[3] for z in lines)
    print("cut",c,"(p,q,holes,eligible pairs,min nonflank debt)",lines,
          "union",int(union.sum()),flush=True)
print("remaining (cut,p,high pair) before / after:",prev,now,
      "(both labels retained at symmetric cut 16)")
print("Bounds use only integer forced red degrees and red subgraphs; survivors are not completions.")
```
