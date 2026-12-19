```python
from itertools import combinations, product, permutations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
N = 25
V = range(N)
E = list(combinations(V, 2))
T = list(combinations(V, 3))

# Hajnal's clique inequality: for any nonempty family of maximum blue
# cliques, |intersection| + |union| >= 2*omega. To add a clique Q,
# the old intersection lost outside Q and Q intersected with the old
# union together form a clique, so their total size is at most omega.
# At a red-degree-14 vertex v, the full oriented classes CONTAINING v
# have union within its closed blue neighbourhood of size 11.
# If any exist, their intersection thus contains >=3 vertices.
# In particular the family is nonempty at every saturated triangle
# anchor: the two classes at the other anchors both contain it.

# First settle the entire 175-edge level. All classes are full. For
# every v its two extra intersection vertices have all fourteen of
# v's red neighbours, hence are blue twins of v. Every twin block
# therefore has size >=3. Each blue K7 contains whole twin blocks
# (else adding an omitted twin gives a blue K8). Every red neighbourhood
# is two disjoint such K7s. Enumerate the resulting integer obstruction.
blocks = [q for k in range(1,3)
          for q in product(range(3,8), repeat=k) if sum(q)==7 and tuple(sorted(q))==q]
weights = sorted({x for q in blocks for x in q})
parts = [(a,b,c) for a,b,c in product(range(9),repeat=3) if 3*a+4*b+7*c==25]
# Every neighbourhood contains equally many weight-3 and weight-4
# blocks. Sum this equality over vertices: each block is counted 14
# times because every vertex in it has the same 14 red neighbours.
survive = [p for p in parts if 14*p[0]==14*p[1]]
assert blocks==[(7,),(3,4)] and not survive
print("175 edges: full-class partitions",blocks,"possible block multiplicities",
      parts,"after double-count",survive,"all 2300 anchor ranks excluded",flush=True)

# For the lower edge levels select two intersection witnesses per
# anchor. The three common groups are disjoint, and the witnesses
# can be named first in their own group BEFORE any ranks are assigned.
# Each full class that contains the anchor must contain both witnesses.
# Impose the same intersection inequality, without naming witnesses,
# on all other vertices of degree 13 or 14.
def make(t,q):
    p=IDPool()
    s=Solver(name="g4")
    add=s.add_clause
    R=[[0]*N for _ in V]
    O=[[0]*N for _ in V]
    for i,j in E:
        e=R[i][j]=R[j][i]=p.id()
        u=O[i][j]=p.id()
        v=O[j][i]=p.id()
        add([-u,-v]);add([-u,e]);add([-v,e]);add([-e,u,v])
    def conj(*xs):
        z=p.id()
        for x in xs: add([-z,x])
        add([z]+[-x for x in xs])
        return z
    def tally(bits,k):
        old=[]
        for x in bits:
            new=[p.id() for _ in range(min(k,len(old)+1))]
            for h,z in enumerate(new):
                a=old[h:h+1]
                b=old[h-1:h] if h else []
                if a: add([-a[0],z])
                add([-x,z]+[-y for y in b])
                add([-z,x]+a)
                if b: add([-z]+a+b)
            old=new
        return old
    def atmost(xs,k):
        if k<0: add([])
        elif k==0:
            for x in xs: add([-x])
        elif k<len(xs):
            s.append_formula(CardEnc.atmost(xs,k,vpool=p,encoding=EncType.seqcounter).clauses)
    classes=[]
    groups=[]
    kernels=[]
    nxt=3
    for i,k in enumerate(t):
        A=list(range(nxt,nxt+6-k));nxt+=6-k
        L=list(range(nxt,nxt+k));nxt+=k
        H=list(range(nxt,nxt+k));nxt+=k
        assert len(A)>=2
        kernels.append([i]+A[:2])
        groups.extend((A[:2],A[2:],L,H))
        classes.extend((set([i]+A+L),set([i]+A+H)))
    groups.append(list(range(nxt,N)))
    fr,fb=set(),set()
    for i in range(3):
        U=classes[2*((i+1)%3)]
        W=classes[2*((i+2)%3)+1]
        for j in V:
            if i==j: continue
            e=tuple(sorted((i,j)))
            if j in U: add([O[i][j]]);fr.add(e)
            elif j in W: add([O[j][i]]);fr.add(e)
            else: add([-R[i][j]]);fb.add(e)
    for C in classes:
        for i,j in combinations(sorted(C),2):
            add([-R[i][j]]);fb.add((i,j))
    assert not fr&fb
    for a,b,c in T:
        for i,j,k in permutations((a,b,c)):
            add([-O[i][j],-O[j][k],-O[i][k]])
    full={}
    six={}
    covered={}
    for d in (0,1):
        loss=[]
        for v in V:
            bits={w:(O[v][w] if d==0 else O[w][v]) for w in V if w!=v}
            z=tally(list(bits.values()),8)
            add([-z[7]])
            full[v,d]=z[6]
            six[v,d]=z[5]
            loss.extend(-x for x in z[:7])
            for w,x in bits.items(): covered[v,d,w]=conj(z[6],x)
        h=tally(loss,q+1)
        add([h[q-1]]);add([-h[q]])
    for v in V:
        # Saturated needs two other common members; degree 13 needs one.
        # If no full class contains v, any distinct names may stand
        # as vacuous witnesses; no blue adjacency is forced in that case.
        if v<3:
            candidate=kernels[v][1:]
        else:
            candidate=[w for w in V if w!=v and all(v not in C or w in C for C in classes)]
        sel=[]
        for w in candidate:
            z=p.id()
            sel.append(z)
            if v<3: add([z])
            for x in V:
                if x==v: continue
                for d in (0,1):
                    pre=[-z,-covered[x,d,v]]
                    if x==w: add(pre)
                    else: add(pre+[O[x][w] if d==0 else O[w][x]])
        if v>=3:
            for d in (0,1):
                add([-full[v,d],-six[v,1-d]]+sel)
            for w in range(len(sel)):
                add([-full[v,0],-full[v,1]]+sel[:w]+sel[w+1:])
            if not sel: add([-full[v,0],-full[v,1]])
    for A,B in combinations(kernels,2):
        for v in A:
            for w in B:
                # The adjacent anchor certifies that a missing join
                # is possible only if both relevant classes are short.
                if v>=3 and w>=3:
                    i,j=A[0],B[0]
                    if (j-i)%3==1:
                        add([-full[v,0],O[v][w]]);add([-full[w,1],O[v][w]])
                    else:
                        add([-full[w,0],O[w][v]]);add([-full[v,1],O[w][v]])
    # Lex order just within each as-yet-unranked interchangeable group.
    for G in groups:
        for i,j in zip(G,G[1:]):
            equal=0
            for v in V:
                if v in (i,j): continue
                a,b=R[i][v],R[j][v]
                pre=[-equal] if equal else []
                add(pre+[-a,b])
                z=p.id()
                add(pre+[-a,-b,z]);add(pre+[a,b,z])
                equal=z
    for A,B in combinations(classes,2):
        C=A|B
        es=list(combinations(sorted(C),2))
        req=comb(len(C)-6,2)-sum(e in fr for e in es)
        free=[-R[i][j] for i,j in es if (i,j) not in fr|fb]
        if req>0: atmost(free,len(free)-req)
    for C in classes:
        for x in set(V)-C: add([R[x][v] for v in C])
    return s,R,kernels

def independent(adj,k):
    out=[]
    def visit(pre,mask,left):
        while mask.bit_count()>=left:
            u=mask&-mask
            mask^=u
            v=u.bit_length()-1
            if left==1: out.append(pre+(v,))
            else: visit(pre+(v,),mask&~adj[v],left-1)
    visit((),(1<<N)-1,k)
    return out

def order_lift(adj,seconds):
    p=IDPool()
    s=Solver(name="m22")
    add=s.add_clause
    lt={}
    for i,j in E:
        z=p.id();lt[i,j]=z;lt[j,i]=-z
    for i,j,k in T:
        add([-lt[i,j],-lt[j,k],lt[i,k]])
        add([lt[i,j],lt[j,k],-lt[i,k]])
    for i,j in E:
        if not ((adj[i]^adj[j]) & ~((1<<i)|(1<<j))): add([lt[i,j]])
        common=adj[i]&adj[j]
        if common.bit_count()<2: continue
        d=p.id()
        for k in V:
            if common>>k&1:
                for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
                    add([-lt[a,b],-lt[b,c],d]);add([-lt[c,b],-lt[b,a],-d])
    blue=[(i,j) for i in V for j in V if i!=j and not (adj[i]>>j&1)]
    old={e:lt[e] for e in blue}
    for t in range(2,8):
        new={e:p.id() for e in blue} if t!=7 else {}
        for (i,j),z in old.items():
            for v in V:
                if v in (i,j): continue
                e=(v,j) if t%2==0 else (i,v)
                if adj[e[0]]>>e[1]&1: continue
                add([-z,-lt[i,v],-lt[v,j]]+([new[e]] if t!=7 else []))
        old=new
    end=monotonic()+seconds
    ans=None
    while monotonic()<end and ans is None:
        s.conf_budget(3000);ans=s.solve_limited()
    if ans is True:
        pos={z for z in s.get_model() if z>0}
        def holds(x): return (abs(x) in pos)==(x>0)
        order=sorted(V,key=lambda v:sum(holds(lt[x,v]) for x in V if x!=v))
        r=[[int(adj[x]>>y&1) for y in order] for x in order]
        rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
               for a,b,c,d in combinations(V,4))
        bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f]
                   or r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
        mask=sum(1<<i for i,(a,b) in enumerate(E) if r[a][b])
        print("CANDIDATE lex-pair little-endian red mask",hex(mask),
              "MC4",rc,"/",comb(N,4),"standard AP8",bc,"/",comb(N,8),flush=True)
        assert not rc and not bc
    s.delete()
    return ans

# These are unordered relaxations: permuting anchor NAMES and, for an
# odd permutation, reversing EVERY arrow preserves all constraints.
# Thus one sorted profile suffices here only. The order lift instead
# tests every physical order on each undirected graph it receives.
profiles=sorted({tuple(sorted(t)) for t in product(range(5),repeat=3) if sum(t)<=4},
                key=lambda t:(-sum(t),t))
print("unranked profile multiplicities",[(t,len(set(permutations(t)))) for t in profiles],flush=True)
results=Counter()
found=False
for q in range(1,5):
    for t in profiles:
        if monotonic()-start>262 or found: break
        s,R,ks=make(t,q)
        limit=min(start+263,monotonic()+(8 if q==1 else 4))
        ans=None
        while monotonic()<limit:
            s.conf_budget(2800);ans=s.solve_limited()
            if ans is not True:
                if ans is False: break
                continue
            yes={z for z in s.get_model() if z>0}
            adj=[sum(1<<j for j in V if R[i][j] in yes) for i in V]
            bad=independent(adj,8)
            if not bad: break
            for Q in bad: s.add_clause([R[i][j] for i,j in combinations(Q,2)])
            ans=None
        s.delete()
        status="UNKNOWN" if ans is None else "profile UNSAT" if not ans else "graph"
        if ans is True:
            assert sum(x.bit_count() for x in adj)==2*(175-q)
            Q=independent(adj,7)
            for seq in ks:
                assert all(all(x in C for x in seq) for C in Q if seq[0] in C) or all(
                    sum((adj[x] & ~adj[y]).bit_count() for y in seq[1:])<=4*q for x in seq[:1])
            ans2=order_lift(adj,2)
            status += ", lift "+str(ans2)
            found=ans2 is True
        results[175-q,status]+=1
        print("edges",175-q,"profile",t,status,"s",round(monotonic()-start,1),flush=True)
    if found or monotonic()-start>262: break
print("census",sorted(results.items()),"counterexample",found)
```
