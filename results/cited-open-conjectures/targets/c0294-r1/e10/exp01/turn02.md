```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from math import comb

hs = ((12,1,0),(8,2,0),(4,3,0),(0,4,0),(5,0,1),(1,1,1))
def profiles(h):
    for pos in product(*(range(n+1) for n in h)):
        q = [0]*(14-sum(h))
        for j,(n,p) in enumerate(zip(h,pos),1):
            q += [j]*p + [-j]*(n-p)
        if sum(q)==-4:
            yield tuple(sorted(q))

# Can the graph minus the exceptional root fail 3-connectivity?
# Partition its 14 vertices into A -> B and two deleted vertices Z.
# For fixed class counts the largest scores go in A and smallest in B:
# this simultaneously gives the most favorable two necessary inequalities.
cap = (2,3,3,3,3)
opts = set()
for z in product(*(range(3) for _ in cap)):
    if sum(z)!=2: continue
    for a in product(*(range(c-d+1) for c,d in zip(cap,z))):
        b = tuple(c-d-e for c,d,e in zip(cap,z,a))
        s,t = sum(a),sum(b)
        if not s*t: continue
        ei = lambda q: comb(sum(q),2)-sum(comb(i,2) for i in q)
        cross = lambda p,q: sum(p)*sum(q)-sum(i*j for i,j in zip(p,q))
        # At most two vertices in A+B+Z point to the root.
        for ab,bb,zb in product(range(3),repeat=3):
            if ab+bb+zb!=2 or ab>s-a[0] or bb>t-b[0] or zb>2-z[0]: continue
            max_A_indeg = ei(a)+cross(a,z)+s-a[0]-ab
            max_B_outdeg = ei(b)+cross(b,z)+bb
            opts.add((s,t,6*s-max_A_indeg,max_B_outdeg-6*t))
for h in hs:
    print("hist",h)
    for q in profiles(h):
        possible = sorted({(s,t) for s,t,lo,hi in opts
                           if sum(q[-s:])>=lo and sum(q[:t])<=hi})
        print("  scores sans root", dict(Counter(q)), "possible (source,sink) sizes",possible)

# Test the small-side/end inequalities of the reported factor reduction.
# For a t-cycle Q, at most sum a_i(3-a_i) cross-pairs are nonedges;
# a_i <= floor(t/2) since consecutive cycle vertices differ in class.
m = {}
for t in range(3,13):
    m[t]=max(sum(i*(3-i) for i in a) for a in product(range(4),repeat=5)
             if sum(a)==t and 2*max(a)<=t)
for h in hs:
    results=[]
    for q in profiles(h):
        x=sorted(q+(4,))
        goodplus=[t for t in m if 2*sum(x[-t:])>=t*(15-t)-3*m[t]]
        goodminus=[t for t in m if -2*sum(x[:t])>=t*(15-t)-3*m[t]]
        results.append([(s,t) for s in goodplus for t in goodminus
                        if s+t==15 or s+t<=12])
    print("possible ordered ends",h,results)
```
