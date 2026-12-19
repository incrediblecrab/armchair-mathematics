```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import cache
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver

# In the 12+12+1 splits (templates 0, 6, 16), X and Y are disjoint
# common-red neighbourhoods. Both have triangle-free red graphs, hence
# come from the 301-mask ordered catalogue. Write z for the last outsider
# (not necessarily last in the order). The three splits have side types
# AA, AB, BB. A root has no blue cross edge; within its side plus z its
# blue degree is exactly 7. Type A has a red-adjacent pair of local red
# degrees 5,5 both blue to z; B has degrees 4,5 with only the latter blue to z.
V=range(12)
ALL=(1<<12)-1
E=list(C(V,2))
eid={e:i+1 for i,e in enumerate(E)}
cnf=[[-eid[a,b],-eid[a,c],-eid[b,c]] for a,b,c in C(V,3)]
cnf += [[eid[a,f],eid[b,f],eid[b,e],eid[c,e],eid[c,d]] for a,b,c,d,e,f in C(V,6)]
catalog=[]
with Solver(name='g4',bootstrap_with=cnf) as s:
    while s.solve():
        bits={v for v in s.get_model() if v>0}
        catalog.append(sum(1<<i for i in range(66) if i+1 in bits))
        s.add_clause([-(i+1) if i+1 in bits else i+1 for i in range(66)])
assert len(catalog)==301

def graph(mask):
    G=nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(e for i,e in enumerate(E) if mask>>i&1)
    return G

def transform(p):
    t=[0]*4096
    for m in range(1,4096):
        b=m&-m
        t[m]=t[m-b]|1<<p[b.bit_length()-1]
    return t

# For each insertion gap, compute ALL colourings of the 12 edges to z
# preserving ordered AP6 avoidance. Each 5-subset gives a one- or two-bit
# forbidden blue attachment when the other path edges are already blue.
contains=[sum(1<<m for m in range(4096) if m>>v&1) for v in V]
patterns=[]
for T in C(V,5):
    for j in range(6):
        W=T[:j]+(-1,)+T[j:]
        path=[W[k] for k in (0,5,1,4,2,3)]
        core,at=0,[]
        for u,v in zip(path,path[1:]):
            if min(u,v)==-1:
                at.append(max(u,v))
            else:
                core|=1<<(eid[tuple(sorted((u,v)))]-1)
        bad=contains[at[0]] if len(at)==1 else contains[at[0]]&contains[at[1]]
        patterns.append((core,bad,0 if j==0 else T[j-1]+1,13 if j==5 else T[j]+1))
def attachments(mask):
    forbidden=[0]*13
    for core,bad,lo,hi in patterns:
        if not core&mask:
            for g in range(lo,hi):
                forbidden[g]|=bad
    bad=(1<<4096)-1
    for f in forbidden:
        bad&=f
    return ((1<<4096)-1)^bad

groups=[]
buckets=defaultdict(list)
for mask in sorted(catalog):
    G=graph(mask)
    key=(tuple(sorted(dict(G.degree()).values())),nx.weisfeiler_lehman_graph_hash(G))
    for ix in buckets[key]:
        rep,_,_,_=groups[ix]
        mp=next(GraphMatcher(G,rep).isomorphisms_iter(),None)
        if mp is not None:
            break
    else:
        ix=len(groups)
        buckets[key].append(ix)
        groups.append([G,mask,0,set()])
        mp={i:i for i in V}
    groups[ix][2]+=1
    tr=transform(mp)
    good=attachments(mask)
    while good:
        b=good&-good
        groups[ix][3].add(tr[b.bit_length()-1])
        good-=b

states={'A':[],'B':[]}
print("unordered 12-vertex red cores:",len(groups),flush=True)
for ix,(G,mask,order_count,att0) in enumerate(groups):
    aut=[transform(mp) for mp in GraphMatcher(G,G).isomorphisms_iter()]
    att={tr[m] for tr in aut for m in att0}
    N=[sum(1<<w for w in G[v]) for v in V]
    deg=[x.bit_count() for x in N]
    @cache
    def alpha(S):
        if not S:
            return 0
        b=S&-S
        return max(alpha(S-b),1+alpha((S-b)&~N[b.bit_length()-1]))
    counts=Counter()
    for typ,ds in [('A',(5,5)),('B',(4,5))]:
        rootpairs={(1<<u)|(1<<v) for u,v in G.edges
                   if tuple(sorted((deg[u],deg[v])))==ds}
        unseen=set(rootpairs)
        while unseen:
            roots=min(unseen)
            orbit={tr[roots] for tr in aut}
            unseen-=orbit
            stabilizer=[tr for tr in aut if tr[roots]==roots]
            allowed=sum(1<<v for v in V if roots>>v&1 and deg[v]==5)
            marks={m for m in att if m&roots==allowed and 1<=m.bit_count()<=9}
            while marks:
                m=min(marks)
                marks-={tr[m] for tr in stabilizer}
                a=m.bit_count()
                redz=ALL^m
                tau=redz.bit_count()-alpha(redz)
                base=tuple(max(0,7-(11-deg[v]+((m>>v)&1))) for v in V)
                surplus=sum(max(0,11-deg[v]+((m>>v)&1)-7) for v in V)
                if surplus>5:
                    continue
                assert not any(base[v] for v in V if roots>>v&1)
                # Cross degrees w_v start at base[v]. For each edge uv red
                # inside redz, w_u+w_v must be >= the opposite cover number,
                # else two untouched opposite vertices complete a red K5 with z.
                redpairs=tuple((u,v) for u,v in G.edges if redz>>u&1 and redz>>v&1)
                states[typ].append((ix,roots,m,66-G.number_of_edges(),a,tau,
                                    base,surplus,redpairs))
                counts[typ]+=1
    print(ix,hex(mask),"ordered masks",order_count,"aut",len(aut),
          "orderable z masks",len(att),"marked states",dict(counts),flush=True)

# Exact minimum of sum(w) subject to the above local inequalities, zero
# root cross degrees, and the degree lower bounds. Budget c<=9 holds since
# c=b-e_B(X)-e_B(Y)-d_B(z)<=90-37-37-7.
def mincross(base,roots,edges,tau):
    if sum(base)>9:
        return 10
    w=list(base)
    best=10
    def dfs(total):
        nonlocal best
        if total>=best:
            return
        worst=0
        for u,v in edges:
            gap=tau-w[u]-w[v]
            if gap>worst:
                worst,i,j=gap,u,v
        if not worst:
            best=total
            return
        if total+worst>=best:
            return
        for di in range(worst+1):
            dj=worst-di
            if (di and roots>>i&1) or (dj and roots>>j&1):
                continue
            w[i]+=di; w[j]+=dj
            dfs(total+worst)
            w[i]-=di; w[j]-=dj
    dfs(sum(w))
    return best

print("marked unordered X+z states:",{t:len(v) for t,v in states.items()},flush=True)
signatures={}
for typ,ss in states.items():
    sig=Counter()
    for ix,roots,m,b,a,tau,base,surplus,edges in ss:
        lower=tuple(mincross(base,roots,edges,t) for t in range(8))
        sig[b,a,tau,lower]+=1
    signatures[typ]=sig
    print(typ,"distinct budget signatures",len(sig),flush=True)
for t,u in [('A','A'),('A','B'),('B','B')]:
    out=Counter()
    for (bx,ax,tx,lx),cnt in signatures[t].items():
        for (by,ay,ty,ly),num in signatures[u].items():
            dz=ax+ay
            if not 7<=dz<=12:
                continue
            for b in (88,89,90):
                c=b-bx-by-dz
                if c>=0 and tx<8 and ty<8 and c>=max(lx[ty],ly[tx]):
                    # Extra blue degrees on each side must be nonnegative.
                    if min(2*bx+ax+c,2*by+ay+c)>=84:
                        out[300-b]+=cnt*num
    assert all(x[5]<8 for x in states[t]+states[u])
    print(t+u,"ordered pairs of marked side states not excluded (not witnesses):",
          {e:out[e] for e in (212,211,210)},flush=True)
```
