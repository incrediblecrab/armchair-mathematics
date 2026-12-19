```python
from itertools import combinations as C, combinations_with_replacement, permutations, chain
from collections import Counter, defaultdict
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()

def limited(s, sec):
    t = Timer(max(.01, sec), s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def check(F, proof, seconds):
    end = monotonic()+seconds
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>end:
                return None
            row = list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-v for v in c])[0]:
                return None
            k+=1
            if not c:
                return k
            s.add_clause(c)

def test(F, sec, chk):
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        ans=limited(s,sec)
        if ans is True:
            pos={v for v in s.get_model() if v>0}
            assert all(any((v in pos if v>0 else -v not in pos) for v in c) for c in F)
            return 'sat',pos
        if ans is None:
            return '?',None
        k=check(F,s.get_proof(),chk)
        return ('excluded',k) if k is not None else ('unchecked',None)

def cap(F,lits,k,top):
    lits=list(lits)
    if k<0:
        F.append([])
    elif k<len(lits):
        cf=CardEnc.atmost(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
        F.extend(cf.clauses)
        top=max(top,cf.nv)
    return top

# p=8 and twelve exceptions. D has 37 or 38 blue edges:
# the lower bound is checked in turn 13 and the upper is four-pass
# peeling. Its RED graph therefore has 28 or 29 edges, is triangle-free,
# has maximum degree 5, and has independence number at most 5. Enumerate
# its entire unordered catalogue, not a sample of 12-vertex colourings.
#
# Root at any degree-5 red vertex. N_red(root) is an independent 5-set.
# The other six vertices H induce a triangle-free graph with alpha<=4
# (the root misses H). Each of the five rows into H is an independent
# subset of H of size <=4. Write delta=sum(4-row_size). For m red edges,
# delta=25+e(H)-m <= 60-2m (the total degree deficit).
def emask(g):
    return sum(1<<j for j,ab in enumerate(C(range(len(g)),2)) if g.has_edge(*ab))

catalogue=[]
buckets=defaultdict(list)
rooted=Counter()
for H in nx.graph_atlas_g():
    if len(H)!=6 or any(nx.triangles(H).values()):
        continue
    he=H.number_of_edges()
    independent=[s for s in range(64) if all(not ((s>>a)&(s>>b)&1) for a,b in H.edges())]
    if max(map(int.bit_count,independent))>4:
        continue
    bysize={i:sorted(s for s in independent if s.bit_count()==i) for i in range(5)}
    autos=[p for p in permutations(range(6))
           if all(H.has_edge(a,b)==H.has_edge(p[a],p[b]) for a,b in C(range(6),2))]
    maps=[{s:sum(1<<p[i] for i in range(6) if s>>i&1) for s in independent} for p in autos]
    for m in (28,29):
        delta=25+he-m
        if not 0<=delta<=60-2*m:
            continue
        def visit(rows,lastdef,defleft):
            if len(rows)==5:
                if defleft:
                    return
                # A nonempty independent J in H can be joined to all
                # neighbour rows missing J. Conversely every independent
                # set not containing the root arises this way or is in N.
                if any(sum(bool(t&s) for t in rows)<s.bit_count() for s in independent):
                    return
                if any(H.degree(i)+sum(t>>i&1 for t in rows)>5 for i in range(6)):
                    return
                key=tuple(sorted(rows))
                if any(tuple(sorted(mp[t] for t in rows))<key for mp in maps):
                    return
                rooted[m]+=1
                g=nx.Graph()
                g.add_nodes_from(range(12))
                g.add_edges_from((0,j) for j in range(1,6))
                g.add_edges_from((6+a,6+b) for a,b in H.edges())
                g.add_edges_from((j,6+i) for j,t in enumerate(rows,1)
                                 for i in range(6) if t>>i&1)
                assert g.number_of_edges()==m and max(dict(g.degree()).values())==5
                sig=(m,tuple(sorted(dict(g.degree()).values())),
                     tuple(sorted(len(set(g[a])&set(g[b])) for a,b in C(range(12),2)
                                  if not g.has_edge(a,b))))
                if not any(nx.is_isomorphic(g,g0) for g0 in buckets[sig]):
                    buckets[sig].append(g)
                    catalogue.append(g)
                return
            left=5-len(rows)
            for deficit in range(lastdef,min(4,defleft//left)+1):
                for t in bysize[4-deficit]:
                    if rows and deficit==lastdef and t<rows[-1]:
                        continue
                    visit(rows+[t],deficit,defleft-deficit)
        visit([],0,delta)
print("D: rooted types",dict(rooted),"unrooted red graphs by edge count",
      dict(Counter(g.number_of_edges() for g in catalogue)),
      "elapsed",round(monotonic()-start,1),flush=True)

# Exact test of orderability for each D graph. Prepend vertices, building
# the physical order from right to left. M contains suffix positions e
# for which c<d<e with cd,ce blue. If the new x sees such an e and a
# later f in blue, every remaining vertex must miss f in blue, or it
# gives the forbidden path a,f,x,e,c,d. This discovers every AP6 at the
# step where its second-smallest vertex is prepended. Memoize failed states
# only by the ENTIRE ordered suffix, so there is no quotient assumption.
def findorder(g,deadline):
    full=(1<<12)-1
    N=[sum(1<<b for b in range(12) if a!=b and not g.has_edge(a,b)) for a in range(12)]
    autos=[tuple(z[i] for i in range(12))
           for z in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    nodes=0
    path=[]
    def visit(rem,M,nei,aut):
        nonlocal nodes
        nodes+=1
        if nodes%4096==0 and monotonic()>deadline:
            raise TimeoutError
        if not rem:
            return tuple(reversed(path))
        todo=rem
        while todo:
            bit=todo&-todo
            x=bit.bit_length()-1
            todo &= ~sum(1<<i for i in {z[x] for z in aut})
            rr=rem^bit
            n=nei[x]
            ec=n&M
            if ec:
                bad=n&((1<<(ec.bit_length()-1))-1)
                if any(N[path[j]]&rr for j in range(len(path)) if bad>>j&1):
                    continue
            mm=M | (n^(1<<(n.bit_length()-1)) if n else 0)
            k=len(path)
            nn=[v|(((N[x]>>i)&1)<<k) for i,v in enumerate(nei)]
            path.append(x)
            out=visit(rr,mm,nn,[z for z in aut if z[x]==x])
            path.pop()
            if out is not None:
                return out
        return None
    try:
        order=visit(full,0,[0]*12,autos)
        if order is not None:
            assert not any(all(not g.has_edge(i,j) for i,j in
                               ((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in C(order,6))
        return ('orderable' if order is not None else 'excluded'),order,nodes
    except TimeoutError:
        return 'unknown',None,nodes

alive=[]
Dstats=Counter()
nodes=0
for g in catalogue:
    if monotonic()-start>80:
        alive.append(g)
        Dstats['untested']+=1
        continue
    status,o,n=findorder(g,min(start+80,monotonic()+1.2))
    Dstats[status]+=1
    nodes+=n
    if status!='excluded':
        alive.append(g)
print("D orderability",dict(Dstats),"DFS nodes",nodes,"remaining",len(alive),
      "red mask sample",[hex(emask(g)) for g in alive[:10]],flush=True)

# Independent cost test. At d=12 all red P-edges must be hit by each
# ordinary column. For each surviving ordered Y graph minimize
# e_blue(P)+e_blue(P,Y) on the true order of P+Y. Combine its certified
# lower bound with e_blue(D) and a separate exact D--Y cut test.
P=tuple(range(8))
Y=tuple(range(8,13))
ij5=tuple(C(range(5),2))
masks=[201,298,340,540,610,897,860,874,969]
lower={}
for m in masks:
    E={ab:j for j,ab in enumerate(C(P+Y,2),1)}
    F=[[E[Y[a],Y[b]] if m>>i&1 else -E[Y[a],Y[b]]] for i,(a,b) in enumerate(ij5)]
    F.extend([E[ab] for ab in C(S,2)] for S in C(P,3))
    F.extend([E[a,b],E[a,y],E[b,y]] for a,b in C(P,2) for y in Y)
    F.extend([-E[a,f],-E[b,f],-E[b,e],-E[c,e],-E[c,d]] for a,b,c,d,e,f in C(P+Y,6))
    nv=len(E)
    for a in P:
        nv=cap(F,[-v for ab,v in E.items() if a in ab],6,nv)
    cost=[v for ab,v in E.items() if ab[0] in P]
    # At least 3 hits per ordinary (its missed P vertices are blue-clique),
    # and 2e(P)+e(P,Y)>=48; so cost >= ceil((48+15)/2).
    lo,hi=32,55
    proofs=0
    satcost=None
    while lo<hi:
        mid=(lo+hi)//2
        f=F.copy()
        cap(f,cost,mid,nv)
        ans,z=test(f,1.8,4)
        if ans=='sat':
            satcost=sum(v in z for v in cost)
            hi=min(hi,satcost)
        elif ans=='excluded':
            lo=mid+1
            proofs+=z
        else:
            break
    lower[m]=lo
    print("Y",m,"prefix cost lower",lo,"feasible cost",satcost,
          "checked additions",proofs,flush=True)

def cut(g,m):
    D=tuple(range(12))
    Y=tuple(range(5))
    E={(a,y):1+5*a+y for a in D for y in Y}
    yedges={ab for j,ab in enumerate(ij5) if m>>j&1}
    ed=66-g.number_of_edges()
    # Contracted graph: D and Y plus first vertex adjacent in blue to
    # every Y; whole graph: P, D and Y with no blue P--D edges.
    budget=min(57-ed-len(yedges),90-lower[m]-ed-len(yedges))
    F=[]
    nv=cap(F,E.values(),budget,60)
    for y in Y:
        req=4-sum(y in ab for ab in yedges)
        nv=cap(F,[-E[a,y] for a in D],12-req,nv)
    for y,z in C(Y,2):
        if (y,z) not in yedges:
            for a,b in g.edges():
                F.append([E[a,y],E[b,y],E[a,z],E[b,z]])
    for T in C(Y,3):
        if not any(ab in yedges for ab in C(T,2)):
            F.extend([E[a,y] for y in T] for a in D)
    return F,budget

# The unordered cuts depend only on the unlabelled Y graph and the
# prefix cost bound, not on which of its nine orders gave that bound.
# Stronger certified infeasibility transfers to smaller budgets only.
cache={}
for m in sorted(masks,key=lambda x:(x.bit_count(),lower[x],x)):
    hist=Counter()
    left=[]
    proofsteps=0
    for g in alive:
        F,budget=cut(g,m)
        key=(emask(g),m.bit_count(),budget)
        if key in cache:
            status=cache[key]
        elif monotonic()-start>257:
            status='untested'
        else:
            status,z=test(F,.65,2)
            if status=='excluded':
                proofsteps+=z
            if status in ('sat','excluded'):
                cache[key]=status
        hist[status]+=1
        if status!='excluded':
            left.append(hex(emask(g)))
    print("12-exception cut Y mask",m,dict(hist),"new RUP additions",proofsteps,
          "remaining D masks",left if len(left)<=20 else left[:5],
          "remaining count",len(left),flush=True)
```
