```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import networkx as nx

# k=4. Isolate the previously unscreened LL shape with a repeated row
# AND column. Test the pure-shore obstruction without fixing cyclic orders.
k, s = 4, 10
def covers(LL):
    R=sorted({a for a,b in LL}); C=sorted({b for a,b in LL})
    out=[]
    for aa in range(1<<len(R)):
        A={r for i,r in enumerate(R) if aa>>i&1}
        for bb in range(1<<len(C)):
            B={c for i,c in enumerate(C) if bb>>i&1}
            if any(a in A and b in B for a,b in LL): continue
            # For a mixed witness I x J, expansion on its low subsets
            # gives |N_LL(A)|+|N_LL^T(B)| >= |I|+|J|+2k-20 = 5.
            ca={b for a,b in LL if a in A}
            rb={a for a,b in LL if b in B}
            if len(ca)+len(rb)>=5: out.append((A,B))
    return out
for e in [(4,4),(0,4),(4,0),(0,1)]:
    z=covers([(i,i) for i in range(4)]+[e])
    print("extra LL edge",e,"mixed label covers",len(z),
          "forced selected low rows/cols",
          (sorted(set.intersection(*(a for a,b in z))),
           sorted(set.intersection(*(b for a,b in z)))) if z else None)
assert not z

# Orient a pure witness toward its private neighbor in HH, i.e. from
# the high copy on its pure shore. At most one pure arrow can leave
# a copy: intersect two tight pure sets containing it. Their tight
# intersection cannot have two private neighbors there (subtract that
# row and apply expansion). The intersection cannot be a singleton.
#
# For ANY pure arrow let u be its pure shore size and v its HH-neighbor
# count. An unequal matching forces v<=4, since u+k-v low slots must
# receive u distinct partners. Subtracting its marked row shows u>=3
# (the remaining nonempty tight set cannot be a singleton of degree 6).
poss=[]
for u in range(3,s+1):
    for v in range(1,k+1):
        low=u+k-v
        if low>s: continue
        d=max(0,6-low)
        # Forest on u+v copies; every one of the u has HH degree >=d.
        if u*d<=u+v-1: poss.append((u,v))
print("minimum pure shore size by HH-neighbor count",
      {v:min(u for u,w in poss if w==v) for v in range(1,5)})
assert min(u for u,v in poss if v==4)>=5

# At the tail of a pure arrow f, the inverse shore of f contains every
# high opposite copy outside its v neighbors AND its private neighbor.
# Other incoming pure shores there are pairwise disjoint and lie in the
# remaining v-1 <= 3 slots. Thus at most one can arrive; if one does,
# its size is 3, and f has v=4 and size >=5. This forbids three pure
# arrows in succession. A connected all-pure component has a unique
# sink (forest + outdegree <=1); its branches have lengths 1 or 2.
# The sink has only 10 opposite high copies for the incoming shores.
branches=[]
for deg in range(6):
    for lengths in combinations_with_replacement((1,2),deg):
        if sum(3 if d==1 else 5 for d in lengths)<=s:
            branches.append(lengths)
print("possible all-pure sink branch lengths",branches)
assert max(1+sum(b) for b in branches)==5
profiles=Counter()
last=[]
for B in combinations_with_replacement(branches,5):
    if sum(1+sum(b) for b in B)!=20: continue
    profiles['size-compatible']+=1
    # In a five-copy component the two incoming pure shores each
    # use >=5 copies, hence partition the opposite high side. Both
    # have v=4 and share their private sink among their HH neighbors:
    # at most 7 high copies on the sink side meet ANY heavy edge.
    if (2,2) in B and B.count(())<3:
        profiles['five-copy component lacks 3 isolates']+=1
        continue
    for sides in product(range(2),repeat=5):
        a=b=0; stars=[0,0]
        for branch,sw in zip(B,sides):
            x=1+branch.count(2); y=len(branch)
            a+=y if sw else x; b+=x if sw else y
            if len(branch)==3: stars[sw]+=1
        if a==b==10:
            key=(tuple(stars),sum(1 for br in B if br==(1,2)))
            if key not in last: last.append(key)
print("component screen",dict(profiles),"remaining HH shapes (stars per side, paths)",last)

# Independently test the final three HH shapes for simultaneous pure
# witnesses. No mixed-cell variables, LL types, or order restrictions.
# Choose complete high-side parts of each witness; test their actual
# disjointness in both directions. This is only a necessary condition.
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
def test(t):
    es=[]; r=c=0
    for a,b in [(3,1),(1,3)]*t+[(2,2)]*(5-2*t):
        es+=([(r+i,c+j) for i in range(a) for j in range(b)] if min(a,b)==1
             else [(r,c),(r+1,c),(r+1,c+1)])
        r+=a; c+=b
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        regs=[]; domains=[]
        for edge in es:
            I,J=([pool.id() for _ in range(s)] for _ in range(2))
            regs.append((I,J)); opts=[]
            for side,(P,Q) in enumerate(((I,J),(J,I))):
                a,b=edge[::(-1 if side else 1)]
                H=[0]*s
                for i,j in es:
                    if side: i,j=j,i
                    H[i]|=1<<j
                for X in range(1,1<<s):
                    if not X>>a&1 or X.bit_count()<3: continue
                    u=X.bit_count(); nb=oth=0
                    rr=[i for i in range(s) if X>>i&1]
                    for i in rr:
                        nb|=H[i]
                        if i!=a: oth|=H[i]
                    if nb^oth!=1<<b: continue
                    v=nb.bit_count(); low=u+4-v
                    if not u<=low<=s or min(H[i].bit_count() for i in rr)+low<6:
                        continue
                    o=pool.id(); opts.append(o)
                    Y=(1023^nb)|(1<<b)
                    for reg,mask in ((P,X),(Q,Y)):
                        for i,q in enumerate(reg):
                            sol.add_clause([-o,q if mask>>i&1 else -q])
            sol.add_clause(opts); domains.append(len(opts))
        for i,j in combinations(range(len(es)),2):
            for axis in (0,1):
                if es[i][1-axis]==es[j][1-axis]:
                    for a,b in zip(regs[i][axis],regs[j][axis]):
                        sol.add_clause([-a,-b])
        print("star pairs",t,"pure-option counts",sorted(domains),
              "simultaneous high-copy shores feasible",sol.solve(),flush=True)
for t in range(3): test(t)
```
