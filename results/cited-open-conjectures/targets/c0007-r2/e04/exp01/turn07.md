```python
from itertools import combinations as C
from collections import Counter
from functools import cache
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Test the 12+12+1 obstruction for EVERY red K4, including those
# containing vertices of degree below 17. In a split from opposite
# edges of a K4, each side has a red edge whose two endpoints have
# zero blue degree across the split. Do not prescribe their degrees.
cores = [int(s,16) for s in (
    '55295ebb415c780','55295ebbc11c780','55295ebbc15c780',
    '5aa8aaafc156780','115295ebba15c680')]
V=range(12)
E=list(C(V,2))
F=4095

def coregraph(h):
    g=nx.empty_graph(12)
    g.add_edges_from(e for i,e in enumerate(E) if h>>i&1)
    return g

# Exact minimum cross degree sum, truncated at 10. Vertex weights must
# cover each red-to-z edge to the opposite side's vertex-cover number.
def lower(base,forbid,edges,t):
    @cache
    def search(w):
        s=sum(w)
        if s>9: return 10
        gap,i,j=max(((t-w[i]-w[j],i,j) for i,j in edges),default=(0,0,0))
        if gap<=0: return s
        if s+gap>9: return 10
        best=10
        for a in range(gap+1):
            b=gap-a
            if (a and forbid>>i&1) or (b and forbid>>j&1): continue
            q=list(w); q[i]+=a; q[j]+=b
            best=min(best,search(tuple(q)))
            if best==s+gap: break
        return best
    return search(base)

states=[]
for ix,h in enumerate(cores):
    g=coregraph(h)
    N=[sum(1<<j for j in g[i]) for i in V]
    deg=[b.bit_count() for b in N]
    aut=list(GraphMatcher(g,g).isomorphisms_iter())
    @cache
    def alpha(S):
        if not S: return 0
        b=S&-S
        return max(alpha(S-b),1+alpha((S-b)&~N[b.bit_length()-1]))
    seen=set()
    for m in range(4096):
        if m in seen: continue
        vs=[v for v in V if m>>v&1]
        seen.update(sum(1<<p[v] for v in vs) for p in aut)
        if alpha(m)>4: continue
        base=tuple(max(0,deg[v]-4-(m>>v&1)) for v in V)
        surplus=sum(max(0,4-deg[v]+(m>>v&1)) for v in V)
        if surplus>5: continue
        S=F^m
        tau=S.bit_count()-alpha(S)
        edges=tuple((u,v) for u,v in g.edges if S>>u&1 and S>>v&1)
        roots=tuple((1<<u)|(1<<v) for u,v in g.edges if base[u]==base[v]==0)
        if not roots: continue
        free=tuple(lower(base,0,edges,t) for t in range(8))
        states.append((ix,m,66-h.bit_count(),len(vs),tau,base,surplus,edges,free,roots))
    print("core",ix,"states admitting a zero-cross red edge before cover bounds",
          sum(x[0]==ix for x in states),flush=True)

@cache
def rooted(i,t,c):
    x=states[i]
    return tuple(r for r in x[9] if lower(x[5],r,x[7],t)<=c)

def sat(x,y,rx,ry,c):
    def v(i,j): return 1+12*i+j
    cnf=[[v(i,j),v(i,l),v(k,j),v(k,l)] for i,k in x[7] for j,l in y[7]]
    for i in V:
        if x[5][i]: cnf.append([v(i,j) for j in V])
        if y[5][i]: cnf.append([v(j,i) for j in V])
    def choose(rs,reverse,top):
        sel=list(range(top+1,top+1+len(rs)))
        cnf.append(sel)
        for q,r in zip(sel,rs):
            for i in V:
                if r>>i&1:
                    cnf.extend([[-q,-(v(j,i) if reverse else v(i,j))] for j in V])
        return top+len(sel)
    top=choose(ry,True,choose(rx,False,144))
    cnf+=CardEnc.atmost(list(range(1,145)),bound=c,top_id=top,
                       encoding=EncType.seqcounter).clauses
    with Solver(name='g4',bootstrap_with=cnf) as s: return s.solve()

out=Counter()
for i,x in enumerate(states):
    for j in range(i+1):
        y=states[j]
        dz=x[3]+y[3]
        if not 7<=dz<=12: continue
        for b in (88,89,90):
            c=b-x[2]-y[2]-dz
            if c<max(x[8][y[4]],y[8][x[4]]): continue
            if x[6]+y[6]+dz-7>2*b-175: continue
            if min(2*x[2]+x[3]+c,2*y[2]+y[3]+c)<84: continue
            out[b,'free']+=1
            rx,ry=rooted(i,y[4],c),rooted(j,x[4],c)
            if rx and ry:
                out[b,'rooted']+=1
                if sat(x,y,rx,ry,c):
                    out[b,'SAT']+=1
                    if out[b,'SAT']==1:
                        print("first rooted relaxation survivor",b,
                              (x[0],hex(x[1])),(y[0],hex(y[1])),c,flush=True)
print("12+12 split tests, unordered side-state pairs:",dict(sorted(out.items())),flush=True)

# Project the result back onto each template. For an internal red edge ij
# in a common-red 12-side, its blue neighbourhood union in the 13 outsiders
# must have size >=2 if double-12 was excluded (otherwise >=1 by R(3,6)).
# Thus p_i+p_j >=2 (or >=1), with p_i=deg_side_red(i)-4+delta_i.
# Match local deficit multisets jointly across all six common-red sides;
# a deficit unit on a shared vertex is counted only once.
ts="""111122223344448888ccf 111122223344448888cde 1111222234444588889ee
111122223444458888acf 111122223444458888ade 111122223344448889cce
11112222334444888bccc 111122223444458889ace 11112222344445888aacd
111122223444478889acc 11112222334444889accc 11112222344445889aacc
11112222333444888cccc 11112222334445888accc 11112222344455888aacc
111122223444568889acc 11112222444555888aaac 111122224445568889aac""".split()
from itertools import combinations_with_replacement as CW

@cache
def minimal_local(s1,s2,bound):
    # Three interchangeable outsider classes in this side relative to its
    # distinguished red edge: singleton first, singleton second, and double.
    minima=set()
    for h in cores:
        g=coregraph(h)
        d=[g.degree(v) for v in V]
        for u in V:
            for v in g[u]:
                if (d[u],d[v])!=(1+s2,1+s1): continue
                groups=[[],[],[]]
                for w in V:
                    if w not in (u,v):
                        typ=int(w not in g[u])+2*int(w not in g[v])
                        assert typ in (1,2,3)
                        groups[typ-1].append(w)
                ds=[max(0,4-x) for x in d]
                if ds[u] or ds[v]: continue
                def rec():
                    if sum(ds)>5: return
                    for a,b in g.edges:
                        gap=bound-(d[a]+ds[a]-4+d[b]+ds[b]-4)
                        if gap>0:
                            for q in range(gap+1):
                                if (q and a in (u,v)) or (gap-q and b in (u,v)): continue
                                ds[a]+=q; ds[b]+=gap-q
                                rec()
                                ds[a]-=q; ds[b]-=gap-q
                            return
                    minima.add(tuple(tuple(sorted(ds[w] for w in group)) for group in groups))
                rec()
    return tuple(sorted(minima,key=lambda z:sum(map(sum,z))))

for ti,t0 in enumerate(ts):
    t=tuple(int(c,16) for c in t0)
    sides=[]
    for i,j in C(range(4),2):
        a,b=1<<i,1<<j
        ls=tuple(tuple(w for w,x in enumerate(t) if x==z) for z in (a,b,a|b))
        sides.append(ls)
    if max(sum(map(len,L))+2 for L in sides)>12: continue
    big=[L for L in sides if sum(map(len,L))==10]
    if not big: continue
    for b in (88,89,90):
        target=2*b-175
        bound=1 if out[b,'SAT'] else 2
        allmins=[minimal_local(len(L[0]),len(L[1]),bound) for L in big]
        # Allocate deficits only to the union of relevant outsider classes.
        relevant=sorted({w for L in big for g in L for w in g})
        alloc=Counter()
        for d in range(target+1):
            for tup in CW(relevant,d):
                cnt=Counter(tup)
                if any(any(cnt[i]>cnt[j] for i,j in zip(group,group[1:]))
                       for L in big for group in L): continue
                for L,mins in zip(big,allmins):
                    ds=tuple(tuple(cnt[w] for w in group) for group in L)
                    if not any(all(all(a<=b for a,b in zip(u,v)) for u,v in zip(z,ds))
                               for z in mins): break
                else: alloc[d]+=1
        print("template",ti,"red",300-b,"12-sides",len(big),"required union",bound,
              "compatible deficit allocations on union, by spent deficit",dict(alloc),flush=True)
```
