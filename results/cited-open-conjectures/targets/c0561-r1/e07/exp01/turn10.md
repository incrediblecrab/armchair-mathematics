```python
# Exact high-cardinality pin certificate. Orient by complementation so the
# >=5 side is the minority. Enumerate exceptional members off the four-layer,
# but bound ALL ways to delete additional four-sets, without a symmetry
# assumption on those deletions.
from itertools import combinations
from math import comb, lcm
from collections import Counter
import numpy as np

V = 511
D = 13                         # Test |H| >= 126-D = 113.
W = (252,224,189,144,84)
ranks = [[v for v in range(512) if v.bit_count()==k] for k in range(10)]
C4 = ranks[4]
def shadow(k,m):
    # Kruskal-Katona: size of the lower shadow of the first m colex k-sets.
    f = sorted(ranks[k])[:m]
    return len({a^(1<<j) for a in f for j in range(9) if a>>j&1})

# Match the <=4 half upward into rank 4 and the >=5 half downward into
# rank 5. These injections preserve cross-incomparability (Hall on adjacent
# layers suffices). q is the number on the minority side. Separately match
# the p strict-lower members into rank 3. Their forbidden four-sets are
# disjoint from the four-sets forbidden by the q strict-upper members.
qp = []
for q in range(1,64):
    dq = shadow(5,q)-q
    if dq>D: continue
    for p in range(min(84,126-q)+1):
        dp = shadow(6,p)-p
        if dp+dq<=D:
            qp.append((q,p))
print("feasible (upper count, strict-lower count) by KK:",qp,flush=True)
# b>0 needs both a strict-upper witness and an at-most-four witness; this
# remains true under complementation. q=0 therefore cannot be a pinned case.
assert max(q for q,p in qp)<=10
den = lcm(*range(1,D+1))
fourbit = {a:1<<i for i,a in enumerate(C4)}
def comparable(a,b):
    return (a&b) in (a,b)
ban = [sum(fourbit[a] for a in C4 if comparable(a,b)) for b in range(512)]

# For a fixed exceptional core G, all remaining members are from L, the
# compatible four-sets. If t more are deleted, a trace cell with v<=t
# witnesses in L and none in G can disappear. Charge its weight/v to each
# witness. The sum of the t largest per-witness charges bounds all losses.
# Cells initially empty are charged once per unshattered set, not per cell.
xs = [x for x in range(512) if x.bit_count()<=4]
trace = []
for x in xs:
    cc = {}
    for a in C4: cc[a&x] = cc.get(a&x,0)|fourbit[a]
    ts = [t for t in range(512) if t&x==t]
    trace.append((x,W[x.bit_count()],[(t,cc.get(t,0)) for t in ts]))
full = (1<<126)-1
cache = {}
def bound(G,F):
    key = tuple(sorted(G))
    if key in cache: return cache[key]
    size = 126-F.bit_count()+len(G)
    tmax = size-(126-D)
    if tmax<0: return {}
    L = full^F
    zeros = 0
    charges = [[0]*126 for _ in range(tmax+1)]
    for x,w,cells in trace:
        supplied = {a&x for a in G}
        needs = [c&L for t,c in cells if t not in supplied]
        if 0 in needs:
            zeros += w
            continue
        for c in needs:
            v = c.bit_count()
            if v>tmax: continue
            assert v>0 and den%v==0
            pay = w*den//v
            while c:
                b=c&-c; c-=b
                charges[v][b.bit_length()-1] += pay
    run=[0]*126
    ans={}
    for t in range(tmax+1):
        run=[x+y for x,y in zip(run,charges[t])]
        d=126-size+t
        # A counted X cannot itself be a selected four-set.
        bmax=F.bit_count()+t
        loss=sum(sorted(run,reverse=True)[:t])
        ans[d]=(42*bmax-252*d+zeros)*den+loss
    cache[key]=ans
    return ans

# Coordinate permutations fixing the ordered prefix permute points freely
# inside each incidence class. Try one mask per vector of class counts.
def extensions(G,classes,rank):
    seen=set()
    for a in ranks[rank]:
        if any(comparable(a,b) for b in G): continue
        typ=tuple((a&c).bit_count() for c in classes)
        if typ in seen: continue
        seen.add(typ)
        yield a,tuple(z for c in classes for z in (c&a,c&~a) if z)

overall={}
for q,p in qp:
    # First bound every individual exceptional member by the hole budget.
    maxholes=D+q+p
    lo=[k for k in range(4) if comb(9-k,4-k)<=maxholes]
    hi=[k for k in range(5,10) if comb(k,4)<=maxholes]
    # The rank sequences below include higher- or lower-rank witnesses if
    # their individual four-shadows fit. Two distinct exceptional masks a,b
    # on the same side exclude a union of four-shadows with known intersection.
    from itertools import combinations_with_replacement
    peak={}; counts=Counter()
    for lows in combinations_with_replacement(lo,p):
        for highs in combinations_with_replacement(hi,q):
            seq=tuple(lows)+tuple(sorted(highs,reverse=True))
            # Safe lower bound for new shadow elements: a new 5-set
            # intersects each previous incomparable upper mask in <=4
            # coordinates, hence shares at most one forbidden 4-set with it.
            # A 3-set analogously shares at most one with each earlier lower
            # mask; opposite sides have disjoint shadows.
            extra=[0]*(len(seq)+1)
            for k in range(len(seq)-1,-1,-1):
                s=seq[k]
                if s==5: inc=max(0,5-sum(v>=5 for v in seq[:k]))
                elif s==3: inc=max(0,6-sum(v<=3 for v in seq[:k]))
                else: inc=0
                extra[k]=extra[k+1]+inc
            visited=set()
            def walk(G,F,classes,k):
                if F.bit_count()+extra[k]>maxholes: return
                state=tuple(sorted(G))
                if state in visited:return
                visited.add(state)
                if k==len(seq):
                    counts[seq]+=1
                    for d,val in bound(G,F).items():
                        if d not in peak or val>peak[d][0]:
                            peak[d]=(val,G)
                    return
                for a,cs in extensions(G,classes,seq[k]):
                    walk(G+(a,),F|ban[a],cs,k+1)
            walk((),0,(V,),0)
    for d,entry in peak.items():
        if d not in overall or entry[0]>overall[d][0]: overall[d]=entry
    print("q,p",q,p,"core reps tested",sum(counts.values()),"integer score bounds",
          {d:z//den for d,(z,G) in sorted(peak.items())},flush=True)
print("overall by |H|:",[(126-d,z//den,G) for d,(z,G) in sorted(overall.items())])
print("unconditionally infeasible cardinalities with b>0:",
      [126-d for d in range(D+1) if d not in overall or overall[d][0]<den])
```
