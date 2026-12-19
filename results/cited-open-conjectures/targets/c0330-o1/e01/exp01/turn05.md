```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
import networkx as nx

# Larger odd exceptions. First allow arbitrary X and arbitrary matching masks,
# imposing cyclic symmetry ONLY on the multiset of reduced core-column masks.
def cyclic_core(d):
    full = (1 << d)-1
    W = np.arange(full+1, dtype=np.int32)
    size = np.array([i.bit_count() for i in range(full+1)])
    unseen = set(range(1,full+1))
    orbs = []
    while unseen:
        m = min(unseen)
        a = m
        o = []
        while a not in o:
            o.append(a)
            a = ((a << 1) & full) | (a >> (d-1))
        unseen.difference_update(o)
        contribution = sum(((W & v) != 0).astype(np.int16) for v in o)
        orbs.append((tuple(o),contribution))
    st = Counter()
    survivors = []
    def visit(start, chosen, U, s):
        # U[W] is the exact number of core vertices missed by W.
        # For a missing c-x, W={x} union Z, where Z is the exceptional
        # part of a common s-clique. Allow two matching endpoints and
        # pretend every internal X edge exists: U[W] <= |W|+1 is necessary.
        small = W[U <= size+1]
        for j in set(chosen):
            m = orbs[j][0][0]
            for x in range(d):
                if m >> x & 1 and not np.any((small & m) == 1 << x):
                    return
        if s >= 4:
            st["core profiles"] += 1
            r = int(U[1])
            assert all(U[1<<x] == r for x in range(d))
            assert np.all(U >= size)
            # q=0 cannot witness even one missing c-x (would require
            # U[W] <= |W|-1). For q>0 each pair must cover X, since a
            # missing x-u needs its mate in the common clique.
            cap = d*r + (d+1)//2  # b+L at most this for a strict improvement
            tight = W[(U == size) & (size >= 2)]
            cols = [m for j in chosen for m in orbs[j][0]]
            missed = [tuple(i for i,m in enumerate(cols) if m>>x&1) for x in range(d)]
            for q in range(1,cap//d+1):
                st["profile,q"] += 1
                # A nonedge xy inside X requires two endpoints from one
                # matching edge, both seeing x,y, and a tight W={x,y} U Z.
                # If only the full W is tight, every other X edge must exist.
                if not len(tight):
                    bmin = comb(d,2)
                elif len(tight)==1 and tight[0]==full:
                    bmin = comb(d,2)-1
                else:
                    bmin = 0
                if q==1:
                    # If both see both endpoints, two vertices missing
                    # distinct singletons in the (s+2)-clique already give H.
                    forced = sum(len(missed[x])==len(missed[y])==1 and missed[x]!=missed[y]
                                 for x,y in combinations(range(d),2))
                    bmin = max(bmin,forced)
                if bmin + d*q <= cap:
                    survivors.append((chosen,s,r,q,bmin,cap))
        # The core-x test above is monotone under adding another column orbit.
        for j in range(start,len(orbs)):
            o,add = orbs[j]
            if U[1]+add[1] <= d+1:
                visit(j,chosen+(j,),U+add,s+len(o))
    visit(0,(),np.zeros(full+1,dtype=np.int16),0)
    print("Cyclic core only, arbitrary X and matching masks: d",d,dict(st),
          "unexcluded",len(survivors),survivors[:3],flush=True)

for d in (5,7,11,13):
    cyclic_core(d)

# No symmetry restrictions on any incidences for d=7. For each possible
# cheapest matching edge estimate r_x from its own missing edges x-u.
# Stage one covers all 1044 X shapes before costlier joint tests start.
clock = monotonic()
d = 7
full = 127
masks = range(128)
size = [v.bit_count() for v in masks]
pairs = sorted(((a,b) for a in masks for b in range(a,128) if a or b),
               key=lambda z:size[z[0]]+size[z[1]])
aa,bb = (np.array(v,dtype=np.int16) for v in zip(*pairs))
cost = np.array([size[a]+size[b] for a,b in pairs],dtype=np.int16)
sub = [sum(1<<z for z in masks if not z&~v) for v in masks]
shapes = [g for g in nx.graph_atlas_g() if len(g)==7]
def data(G):
    N = [sum(1<<y for y in G[x]) for x in range(7)]
    cl = [z for z in masks if all(not z&~(N[x]|1<<x) for x in range(7) if z>>x&1)]
    om = np.array([max(size[z] for z in cl if not z&~v) for v in masks],dtype=np.int16)
    C = np.empty((len(cost),7),dtype=np.int16)
    for x,nxmask in enumerate(N):
        bit = 1<<x
        lim = 2+om[nxmask]
        ax,bx = (aa&bit)!=0,(bb&bit)!=0
        both = 1+om[nxmask&aa&bb]
        va = np.where(ax,lim,np.maximum(om[nxmask&aa],np.where(bx,both,0)))
        vb = np.where(bx,lim,np.maximum(om[nxmask&bb],np.where(ax,both,0)))
        C[:,x] = np.minimum(va,vb)
    sums = C.sum(axis=1)
    ub = np.where(sums>=4,np.maximum(0,(sums+4-G.number_of_edges())//cost),0)
    return N,cl,C,ub

bounds=[int(data(g)[3].max()) for g in shapes]
print("d=7 arbitrary masks, all X shapes; cheapest-pair upper bound on q:",
      sorted(Counter(bounds).items()),flush=True)
deadline=clock+251
class Cutoff(Exception): pass

def refine(G,q):
    N,cl,C,ub = data(G)
    b=G.number_of_edges()
    ix=np.flatnonzero(ub>=q)
    boxes={}
    for i in ix:
        v=tuple(map(int,C[i]))
        t=max(4,q*int(cost[i])+b-4)
        boxes[v]=min(boxes.get(v,t),t)
    prev=[next((j for j in range(i-1,-1,-1) if not (N[i]^N[j])&~(1<<i|1<<j)),-1)
          for i in range(7)]
    seen=set()
    tests=0
    def check(r):
        M=sum(r)
        budget=M+4-b
        fit=np.flatnonzero(np.all(C>=r,axis=1))
        if not len(fit): return False
        lo=int(cost[fit[0]])
        fit=fit[cost[fit]<=budget-(q-1)*lo]
        if not len(fit): return False
        mx=[0]*128
        sm=[0]*128
        for z in range(1,128):
            v=z&-z
            a=r[v.bit_length()-1]
            mx[z]=max(mx[z^v],a)
            sm[z]=sm[z^v]+a
        smin=max(4,max(r))
        uni=[max(mx[z],smin-M+sm[z]) for z in masks]
        @lru_cache(None)
        def permits(base,h,core):
            elig=full
            for x in range(7):
                if base>>x&1: elig &= N[x]
            return sum(1<<z for z in cl if not z&~elig and uni[base|z]<=size[z]+h
                       and (not core or not z or 1+mx[z]<=size[z]+h))
        duties=[]
        for x in range(7):
            bx=1<<x
            if r[x] and not permits(bx,0,True):
                duties.append((bx,True))
            for y in range(x):
                base=bx|1<<y
                if not N[x]>>y&1 and not permits(base,0,False):
                    duties.append((base,False))
        groups={}
        for i in fit:
            a,bp=pairs[i]
            first=None
            bad=False
            for x in range(7):
                bx=1<<x
                ex=int(not a&bx)+2*int(not bp&bx)
                nmiss=r[x]+size[ex]
                if nmiss<=1:
                    if first is not None and (first!=(ex,nmiss) or nmiss==0):
                        bad=True;break
                    first=(ex,nmiss)
                for v,w in ((a,bp),(bp,a)):
                    if not v&bx and not (permits(bx,0,False)&sub[v] or
                            (w&bx and permits(bx,1,False)&sub[v&w])):
                        bad=True;break
                if bad: break
            if bad: continue
            can=0
            for j,(base,ct) in enumerate(duties):
                if ((a&base)==base and permits(base,1,ct)&sub[a] or
                    (bp&base)==base and permits(base,1,ct)&sub[bp] or
                    (a&bp&base)==base and permits(base,2,ct)&sub[a&bp]):
                    can |= 1<<j
            c=int(cost[i])
            groups[can]=min(groups.get(can,c),c)
        if not groups: return False
        lo=min(groups.values())
        opts=sorted(groups.items(),key=lambda z:z[1])
        @lru_cache(None)
        def cover(left,need,cap):
            if cap<left*lo:return False
            if not need:return True
            if not left:return False
            bit=need&-need
            for a,c in opts:
                if c+(left-1)*lo>cap:break
                if a&bit and cover(left-1,need&~a,cap-c):return True
            return False
        return cover(q,(1<<len(duties))-1,budget)

    for box,t in boxes.items():
        tail=[sum(box[j:]) for j in range(8)]
        r=[0]*7
        def gen(i,v):
            if i==7:
                yield tuple(r)
                return
            a=max(0,t-v-tail[i+1],r[prev[i]] if prev[i]>=0 else 0)
            for k in range(a,box[i]+1):
                r[i]=k
                yield from gen(i+1,v+k)
        for r0 in gen(0,0):
            if r0 in seen:continue
            seen.add(r0)
            tests+=1
            if tests%64==0 and monotonic()>deadline: raise Cutoff
            if check(r0):return tests,r0
        if monotonic()>deadline:raise Cutoff
    return tests,None

for q in range(max(bounds),1,-1):
    tested=live=0
    first=None
    order=sorted((i for i in range(len(shapes)) if bounds[i]>=q),
                 key=lambda i:(shapes[i].number_of_edges(),i))
    done=0
    try:
        for i in order:
            if monotonic()>deadline:raise Cutoff
            nprof,r=refine(shapes[i],q)
            tested+=nprof
            if r is not None:
                live+=1
                if first is None:first=(list(shapes[i].edges()),r)
            done+=1
    except Cutoff:
        print("PARTIAL q",q,"finished shortlisted shapes",done,"of",len(order),
              "profile tests on finished shapes",tested,"shapes passing necessary test",live,
              "first abstract survivor",first,flush=True)
        break
    print("COMPLETE q",q,"shortlisted shapes",done,"profile tests",tested,
          "shapes passing necessary test",live,"first abstract survivor",first,flush=True)
```
