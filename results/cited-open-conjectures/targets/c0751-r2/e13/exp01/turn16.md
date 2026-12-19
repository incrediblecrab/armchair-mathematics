```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Global test in the 33-color branch. Each variable counts projective
# lines of one type. Track not just the number of colors on the line:
# distinguish a color paired within one spatial level (a trapezoid)
# from one paired across two levels. Each of the 33 colors has exactly
# ONE trapezoid plane. Every spatial triangle is counted exactly once.
#
# Impose Melchior on (i) the colors, (ii) the color star of each site,
# (iii) each ten-site quotient and its eight-light subset. Also impose it
# on all sufficiently large subsets of each, summing exactly by incidence.
# Test whether these constraints already contradict the bound <=10
# ordinary lines per color from turns 8--12.

def parts(n,k,lo=1):
    if k==0:
        if n==0: yield ()
        return
    for a in range(lo,min(6,n//k)+1):
        for s in parts(n-a,k-1,a):yield (a,)+s

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def mel(N,k,q):
    # Total contribution of a k-point projective line over all
    # q-subsets of an N-point noncollinear projective point set.
    return sum((3-i)*C(k,i)*C(N-k,q-i) for i in range(2,k+1))

# Edge IDs don't matter for this RELAXATION; keep which level contains
# each base of each color. The cap for internal pairs in a K4 is two:
# the diagonals of a parallelogram cannot be parallel. For k=5,6 the
# weaker degree/matching bound suffices. Outside mates can only come
# from a different level. Do not reject a real plane for lack of order
# information; permissive local inventories only enlarge the search.
def local(s):
    sizes=tuple(a for a in s if a>=2)
    loads=tuple(C(a,2) for a in sizes)
    imax={2:0,3:0,4:2,5:5,6:9}
    for intr in product(*(range(imax[a]+1) for a in sizes)):
        deg=tuple(a-2*b for a,b in zip(loads,intr))
        if min(deg)<0:continue
        @lru_cache(None)
        def pair(d):
            if not any(d):return ((),)
            if 2*max(d)>sum(d):return ()
            i=next(i for i,v in enumerate(d) if v)
            res=set()
            for j in range(i+1,len(d)):
                if not d[j]:continue
                t=list(d);t[i]-=1;t[j]-=1
                for c in pair(tuple(t)):
                    res.add(tuple(sorted(((sizes[i],sizes[j]),)+c)))
            return tuple(res)
        inside=tuple(sorted(a for a,n in zip(sizes,intr) for _ in range(n)))
        for ext in pair(deg):yield inside,ext

def marks(s,inside,ext):
    # For each d on this projective line, give the occupancies of its
    # ten quotient sites, then of its eight singleton sites. In the
    # latter, the four endpoints supporting d have been removed entirely.
    for a in inside:
        q=list(s);i=q.index(a);q[i]-=2
        l=list(s);l[i]-=4
        yield q,l
    for a,b in ext:
        q=list(s);i=q.index(a);j=next(j for j,k in enumerate(q) if j!=i and k==b)
        q[i]-=1;q[j]-=1
        l=list(s);l[i]-=2;l[j]-=2
        yield q,l

types=[]
# Necessary (number of levels, number of colors) table from turn 3.
sizes_ok={4:{6,7,8,9,10},6:{3,4,5,6,8},8:{2,3,5}}
for m in (4,6,8):
    for s in parts(12,m):
        e=sum(C(a,2) for a in s)
        if e%2 or e//2 not in sizes_ok[m]:continue
        for inside,ext in sorted(set(local(s))):
            types.append((s,inside,ext))
print("Global projective line types:",len(types),
      "by (levels,colors):",dict(sorted(Counter((len(s),len(i)+len(e))
                       for s,i,e in types).items())),flush=True)

# Choose bounds so that NO sampled subset is collinear; then its
# Melchior RHS is 3. In a star any one line has <=5 other sites.
# In a quotient (or eight-light subset) any affine line contains
# <=6 sites, by the six-site spatial plane cap proved in turn 3.
descs=[('color pairs',528,528),('triangles',220,220),
       ('trapezoid planes through colors',33,33),
       ('light pairs over pencils',33*28,33*28),
       ('quotient pairs over pencils',33*45,33*45)]
for name,N,num,qmin in [('colors',33,1,11),('stars',11,12,6),
                        ('quotients',10,33,7),('lights',8,33,7)]:
    for q in range(qmin,N+1):
        descs.append(((name,N,q),3*num*C(N,q),None))

def column(t):
    s,ins,ext=t
    r=len(ins)+len(ext)
    ml=list(marks(s,ins,ext))
    col=[C(r,2),sum(C(a,3) for a in s),len(ins),
         sum(C(a,2) for _,v in ml for a in v),
         sum(C(a,2) for v,_ in ml for a in v)]
    for (name,N,q),_,_ in descs[5:]:
        if name=='colors':x=mel(N,r,q)
        if name=='stars':x=sum(a*mel(N,a-1,q) for a in s)
        if name=='quotients':x=sum(mel(N,a,q) for v,_ in ml for a in v)
        if name=='lights':x=sum(mel(N,a,q) for _,v in ml for a in v)
        col.append(x)
    return tuple(col)

cols=[column(t) for t in types]
rows=[list(r) for r in zip(*cols)]
# Reduce large binomial coefficients before calling the proposal solver.
# An accepted inventory is checked separately in unscaled Python integers.
def solve(K,levels,limit_ord):
    ix=[i for i,(s,ins,ext) in enumerate(types) if max(s)<=K and len(s) in levels]
    if not ix:
        print("No types",K,levels);return
    mem=[([r[i] for i in ix],lo,hi) for r,(_,lo,hi) in zip(rows,descs)]
    ordrow=[int(len(types[i][1])+len(types[i][2])==2) for i in ix]
    if limit_ord is not None:mem.append((ordrow,0,33*limit_ord//2))
    arr=[];lb=[];ub=[]
    for r,lo,hi in mem:
        sc=max(1,max(map(abs,r)),abs(lo or 0),abs(hi or 0))
        arr.append([a/sc for a in r]);lb.append(lo/sc if lo is not None else -np.inf)
        ub.append(hi/sc if hi is not None else np.inf)
    res=milp(ordrow,integrality=np.ones(len(ix)),bounds=Bounds(0,528),
             constraints=LinearConstraint(arr,lb,ub),
             options={'time_limit':10,'mip_rel_gap':0.0})
    tag=(K,sorted(levels),limit_ord)
    if res.x is None:
        print("No checked inventory",tag,"solver status",res.status,
              "(NOT an exact infeasibility claim)",flush=True)
        return
    x=list(map(lambda a:int(round(a)),res.x))
    vals=[sum(a*b for a,b in zip(r,x)) for r,lo,hi in mem]
    assert all(v>=lo and (hi is None or v<=hi)
               for v,(r,lo,hi) in zip(vals,mem))
    assert min(x)>=0
    used=[(types[i],v) for i,v in zip(ix,x) if v]
    print("Checked inventory",tag,"ordinary lines",sum(a*b for a,b in zip(ordrow,x)),
          "line sizes",dict(sorted(sum((Counter({len(a)+len(b):v})
          for (s,a,b),v in used),Counter()).items())),
          "global Melchior excess",sum((3-len(a)-len(b))*v for (s,a,b),v in used)-3,
          flush=True)
    if K==4 and levels=={4,6,8}:
        print("Explicit integer solution (level sizes, internal base sizes,"
              " external size pairs; multiplicity):",used,flush=True)

for K,levels in [(4,{4,6,8}),(4,{6,8}),(5,{6,8}),(6,{6,8}),(6,{4,6,8})]:
    solve(K,levels,10)
```
