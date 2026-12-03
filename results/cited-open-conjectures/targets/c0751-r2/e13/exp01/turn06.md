```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb

# Test high-ordinary pencils of a doubled anchor d, in the all-double
# branch. Work with its two double fibers and eight singleton fibers.
# A clean plane (other than the HH plane) has no singleton-singleton
# quotient pair, but does contain a heavy-light pair. Such a plane must
# contain exactly H1-i and H2-j: each heavy can occur only once, and one
# pair alone gives odd m. In space the two edges from the first double
# fiber to i must match the two from the second to j. If M1,M2 are the
# spatial midpoints of the fibers, the widths force
#       p_j = M2 + s*rho*(p_i-M1),  s=+1 or -1,
# with the SAME positive rho in all clean planes. Thus clean planes
# define a partial injection on the eight singleton sites.

def parts(n,lo=1):
    if not n:
        yield ()
    for k in range(lo,n+1):
        for p in parts(n-k,k):
            yield (k,)+p

# Enumerate unordered plane shapes, distinguishing the two heavy sites.
# q=(l,h) describes a row with l light and h heavy quotient sites.
rows=[(l,h) for l in range(9) for h in range(3) if l+h]
@lru_cache(None)
def rowsets(l,h,k,start):
    if not k:
        return ((),) if (l,h)==(0,0) else ()
    res=[]
    for j in range(start,len(rows)):
        a,b=rows[j]
        if a<=l and b<=h:
            res.extend(((a,b),)+p for p in rowsets(l-a,h-b,k-1,j))
    return tuple(res)

def metrics(p):
    return (sum(comb(l,2) for l,h in p),sum(l*h for l,h in p),
            sum(comb(h,2) for l,h in p))
shapes=[]
for k in (4,6,8):
    for p in rowsets(8,2,k,0):
        ll,lh,hh=metrics(p)
        if ll%2:   # ll+2*lh+4*hh transverse-to-d edges must pair
            continue
        shapes.append((p,ll,lh,hh))
special=[(p,ll,lh) for p,ll,lh,hh in shapes if hh]
other={(ll,lh) for p,ll,lh,hh in shapes if not hh and ll and (ll,lh)!=(2,0)}
# A shape with (ll,lh,hh)=(2,0,0) has two projective colors
# and is necessarily ordinary. (0,2,0) is clean.
assert {(ll,lh) for p,ll,lh,hh in shapes if not hh and not ll}=={(0,2)}

@lru_cache(None)
def spend(a,b):
    if min(a,b)<0:return False
    if a==b==0:return True
    return any(spend(a-x,b-y) for x,y in other if x<=a and y<=b)

# Clean graph components are directed paths or directed cycles. No clean
# arc can touch the HH axis in the quotient. A cycle therefore forces
# rho=1 by following the absolute transverse-to-axis coordinate.
# Two successive maps of the same sign make three distinct spatial sites
# collinear (a homothety orbit, or a translation orbit). With alternating
# signs even the every-other subsequence is a homothety orbit. Hence no
# simple path has four edges; a cycle can only be a 2-cycle of minus maps
# or an alternating 4-cycle. For rho=1 each plus arc has exactly vector
# M2-M1, so at most two such undirected edges exist in the full coloring.
def comps(unit):
    out=[]
    for n in range(1,5):
        seqs=[()] if n==1 else [tuple((-1)**(j+t) for j in range(n-1)) for t in (0,1)]
        for signs in seqs:
            out.append((n,n-1,signs,False))
    if unit:
        out.extend([(2,2,(-1,-1),True),(4,4,(1,-1,1,-1),True)])
    return out

@lru_cache(None)
def graphs(unit,c):
    opts=comps(unit)
    ans=[]
    def go(start,n,e,ps,g):
        if not n:
            if not e:ans.append(tuple(g))
            return
        for j in range(start,len(opts)):
            v,f,s,cy=opts[j]
            if v<=n and f<=e and (not unit or ps+s.count(1)<=2):
                go(j,n-v,e-f,ps+s.count(1),g+[opts[j]])
    go(0,8,c,0,[])
    return ans

# The HH plane has the two heavy sites at y=0. The other quotient rows
# are distinct nonzero heights. In a component of clean arcs write each
# nonzero height as sign * rho^t * |y_root|. Root sign and magnitude are
# free. Enumerate all row identifications, INCLUDING accidental extra
# equalities between different components. For nonunit rho the exponents
# are real up to a free additive offset per group of linked components.
# Integer offsets suffice inside a linked group since all intrinsic
# exponent differences are integers. Disjoint groups can be kept formal.
def profiles(graph,unit):
    components=[]
    for n,e,s,cycle in graph:
        y=[(1,0)]
        for a in s[:n-1]:
            sg,t=y[-1];y.append((sg*a,t+int(not unit)))
        components.append((n==1,tuple(y)))
    # merged groups of signed powers; each group is normalized up to
    # a sign flip and a common shift. Distinct groups have unrelated scale.
    def canon(D):
        low=min(t for sg,t in D)
        return min(tuple(sorted((sg*flip,t-low,k) for (sg,t),k in D.items()))
                   for flip in (-1,1))
    states={(0,())}
    for iso,yy in components:
        nxt=set()
        for axis,gs in states:
            if iso:nxt.add((axis+1,gs))
            # Merge this component with any subset of existing groups.
            # In the FINAL intersection graph of coincident heights one
            # can instead freely order components within each group. To
            # avoid assuming this insertion order is connected, enumerate
            # final groups below if there are >1 pre-existing groups.
            D=Counter(yy)
            nxt.add((axis,tuple(sorted(gs+(canon(D),)))))
            # A common point with the new component determines the
            # translation/sign of each chosen old group independently.
            def joins(i,D0,untouched,joined):
                if i==len(gs):
                    if joined:
                        nxt.add((axis,tuple(sorted(tuple(untouched)+(canon(D0),)))))
                    return
                g=gs[i]
                joins(i+1,D0,untouched+[g],joined)
                transforms={(a*sg,t0-t) for a,t0 in D for sg,t,k in g}
                for flip,shift in transforms:
                    moved=Counter({(sg*flip,t+shift):k for sg,t,k in g})
                    # Old groups were disjoint in this state: if any
                    # collide now, that case already occurred as a
                    # pre-merged state. Keeping it too is a safe relaxation.
                    joins(i+1,D0+moved,untouched,True)
            joins(0,D,[],False)
        states=nxt
    return {(a,tuple(sorted(k for g in gs for sg,t,k in g))) for a,gs in states}

@lru_cache(None)
def possible(c):
    ret=defaultdict(set)
    for unit in (True,False):
        for g in graphs(unit,c):
            for key in profiles(g,unit):
                ret[key].add("unit" if unit else "nonunit")
    return ret

# Compare the clean graph against the full pair budget, not just against
# the single special plane. Other nonordinary planes are a relaxation:
# only their pair counts are imposed, not label-by-label compatibility.
for o in (14,13,12,11):
    raw=Counter(); passed=Counter();spassed=set();before=set()
    for p,ll,lh in special:
        if ll>28-2*o:continue
        axis=next(l for l,h in p if h==2)
        key=axis,tuple(sorted(l for l,h in p if h==0))
        for c in range(9):
            if not spend(28-2*o-ll,16-lh-2*c):continue
            raw[c]+=1;before.add(key)
            modes=possible(c).get(key,set())
            if modes:
                passed[c]+=1
                spassed.add((key,c,tuple(sorted(modes))))
    print("ordinary",o,"(HH shape, clean-count) budgets before / after:",
          sorted(raw.items()),sorted(passed.items()),flush=True)
    print("surviving HH signatures (axis lights, other row sizes), clean count, width modes:",
          sorted(spassed),flush=True)
```
