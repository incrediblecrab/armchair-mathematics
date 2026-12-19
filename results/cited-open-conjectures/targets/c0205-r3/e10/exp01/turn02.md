```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
import networkx as nx
import numpy as np

# For a heavy leaf of excess one, its own shore cannot have size two.
# Its other shore vertex would have to be a light neighbor of the leaf
# (the leaf must use all three available non-crossing slots), but also
# have degree <=3 in the same direction as the leaf. A and B are disjoint.
# Thus charge an extra unit at each such leaf before propagating the
# disjoint-shore inequalities along its tree.
@cache
def shapes(j):
    gs = [nx.empty_graph(1)] if j == 1 else nx.nonisomorphic_trees(j)
    out = []
    for g in gs:
        g = nx.convert_node_labels_to_integers(g)
        adj = tuple(tuple(g[i]) for i in range(j))
        col = nx.bipartite.color(g)
        out.append((adj, tuple(col[i] for i in range(j)), tuple(nx.center(g))))
    return out

def library(n,a,b,t,e,c):
    r,s = b+t,a+t
    target = (r,s,e-r,e-s,t,t)
    lib = defaultdict(set)
    for j in range(1,min(n-4,r+s-c+1)+1):
        for adj,col,centers in shapes(j):
            for flip in range(2):
                R = tuple(i for i in range(j) if col[i] == flip)
                C = tuple(i for i in range(j) if col[i] != flip)
                if len(R)>r or len(C)>s: continue
                for er in range(min(e-r,n-4-j)+1):
                    for ec in range(min(e-s,n-4-j-er)+1):
                        for xr,xc in product(combinations_with_replacement(R,er),
                                             combinations_with_replacement(C,ec)):
                            d = [1]*j
                            for i in xr+xc: d[i] += 1
                            if sum(d)+sum(di==1 and len(v)==1 for di,v in zip(d,adj)) > n-4:
                                continue
                            for zr,zc in product((-1,)+R if t else (-1,),
                                                 (-1,)+C if t else (-1,)):
                                if zr>=0 and zc in adj[zr]: continue
                                if any(not 0<=3+d[i]-len(adj[i])<=b-1+(i==zr) for i in R): continue
                                if any(not 0<=3+d[i]-len(adj[i])<=a-1+(i==zc) for i in C): continue
                                labels = [(int(i in C),d[i],int(i in (zr,zc))) for i in range(j)]
                                def rec(i,p):
                                    return labels[i],tuple(sorted(rec(k,i) for k in adj[i] if k!=p))
                                sig = (len(R),len(C),er,ec,int(zr>=0),int(zc>=0))
                                lib[sig].add(min(rec(i,-1) for i in centers))
    return {s:sorted(ts) for s,ts in lib.items()},target

def forests(lib,target,c):
    def go(need,k,last):
        if not k:
            if not any(need): yield ()
            return
        for s in ([need] if k==1 else lib):
            if s not in lib or any(x>y for x,y in zip(s,need)): continue
            rem = tuple(y-x for x,y in zip(s,need))
            for j,tree in enumerate(lib[s]):
                key=(s,j)
                if last is not None and key<last: continue
                for tail in go(rem,k-1,key): yield (tree,)+tail
    yield from go(target,c,None)

def unpack(f,n,a,b,t):
    # Return both orientations on the *physical* vertices, with z identified.
    off=[a,0]
    deg=[[3]*n for _ in range(2)]
    nbr=[[0]*n for _ in range(2)]
    comps=[]
    for tree in f:
        vertices=[]
        def go(tree,parent):
            (side,d,z),kids=tree
            if z: v=n-1
            else:
                v=off[side]; off[side]+=1
            deg[side][v]=3+d
            vertices.append((side,v))
            if parent is not None:
                nbr[side][v] |= 1<<parent
                nbr[1-side][parent] |= 1<<v
            for kid in kids: go(kid,v)
        go(tree,None)
        comps.append(vertices)
    assert off==[a+b,a]
    return deg,nbr,comps

@cache
def tables(n,a,b):
    v=np.arange(1<<n,dtype=np.int32)
    pc=np.array([i.bit_count() for i in range(1<<n)],dtype=np.int8)
    A=(1<<a)-1
    B=((1<<b)-1)<<a
    return v,pc,(A,B)

def leaf_screen(f,n,a,b,t,q):
    deg,nbr,comps=unpack(f,n,a,b,t)
    V,pc,AB=tables(n,a,b)
    # E[K]: vertices that can fit every outgoing (respectively incoming)
    # arc inside K. Ignore joint realization; failures are still conclusive.
    Es={}
    leaves=[]
    for comp in comps:
        L=[(s,i) for s,i in comp if nbr[s][i].bit_count()==1]
        slack=n-4-sum(deg[s][i]-3 for s,i in comp)-sum(deg[s][i]==4 for s,i in L)
        assert slack>=0
        for s,i in L:
            own=deg[s][i]-3+(deg[s][i]==4)
            leaves.append((slack,s,i,own))
    for slack,s,x,own in sorted(leaves):
        low,light=AB[s],AB[1-s]
        if s not in Es:
            E=np.zeros(len(V),dtype=np.int32)
            for i in range(n):
                bit=1<<i
                if low&bit:
                    # At least 3-t disjoint A->B arcs are required. No single
                    # endpoint can use more than q-(3-t)+1 of the q arcs.
                    cap=pc[V&(~light)&(~bit)]+np.minimum(pc[V&light], q-(3-t)+1)
                    ok=cap>=3
                else:
                    h=nbr[s][i]
                    ok=((V&h)==h)&(pc[V&light&(~bit)]>=deg[s][i]-h.bit_count())
                E |= np.where(ok & ((V&bit)!=0),bit,0)
            Es[s]=E
        E=Es[s]
        # K = own shore union separator, W = complement of K.
        # All of K except root and at most two separators must fit in K.
        # With q+t<4, a pure shore is compulsory if the far shore meets light.
        if q+t<4:
            E=np.where((V&light)==light,E,E&~low)
        bit=1<<x
        ok=((V&bit)!=0)&((V&nbr[s][x])==0)&(pc>=own+3)&(pc<=own+3+slack)
        ok &= (pc[V&light&~bit]>=deg[s][x]-1)&(pc[V&~bit&~E]<=2)
        if not np.any(ok): return False
    return True

for n in range(10,15):
    for a in range(4,n//2+1):
        for b in range(a,n-a+1):
            t=n-a-b
            for c in range(1,n+t):
                h=n+t-c
                for q in range(max(0,3-t),min(3*a,h)+1):
                    e=h-q-3*t
                    if e<b+t or 2*e>c*(n-4): continue
                    if n==14 and (a,b,t,q,h)!=(6,7,1,2,13): continue
                    lib,target=library(n,a,b,t,e,c)
                    counted=Counter()
                    ex=Counter()
                    for f in forests(lib,target,c):
                        counted['leaf weight']+=1
                        if leaf_screen(f,n,a,b,t,q):
                            counted['local leaf shore']+=1
                            if n==14:
                                deg,_,_=unpack(f,n,a,b,t)
                                ex['z' if deg[1][-1]==5 else 'A']+=1
                    print((n,a,b,t,q,h),dict(counted),'order-14 location',dict(ex),flush=True)
```
