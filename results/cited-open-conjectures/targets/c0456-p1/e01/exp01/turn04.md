```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Check the possible loophole that a join is planar only after re-embedding
# the punctured patches. Keep exactly the exposed vertex sets tested before.
P = nx.Graph()
for i in range(5):
    a,b,c = 3*i+1,3*i+2,3*i+3
    P.add_edges_from([(a,b),(b,c),(c,a),(0,a)])
P.add_edges_from([(2,6),(5,9),(8,2),(3,12),(11,15),(14,3)])
ok, emb = nx.check_planarity(P)
assert ok
rot = emb.get_data()
def canon(w):
    w = tuple(w)
    return min(a[i:]+a[:i] for a in (w,w[::-1]) for i in range(len(a))) if w else ()
def walks(r):
    nxt = {(u,v):(v,ns[i-1]) for v,ns in r.items() for i,u in enumerate(ns)}
    while nxt:
        x = start = next(iter(nxt))
        w = []
        while True:
            w.append(x[0])
            x = nxt.pop(x)
            if x == start: break
        yield canon(w)
faces = set(walks(rot))
five = [frozenset(s) for s in combinations(range(16),5)
        if all(not P.has_edge(a,b) for a,b in combinations(s,2))]
assert len(five)==133

def sub(s,w):
    if len(s)>len(w): return False
    for v in (w,w[::-1]):
        for i,x in enumerate(v):
            if x != s[0]: continue
            j=1
            for y in v[i+1:]+v[:i]:
                if j<len(s) and s[j]==y: j+=1
            if j==len(s): return True
    return False

def patch(D):
    D=frozenset(D)
    H=P.subgraph(set(P)-D).copy()
    old={w for w in faces if not D.intersection(w)}
    W,=set(walks({a:[b for b in rot[a] if b not in D] for a in H}))-old
    eligible=set(W)
    F=[s for s in five if s.isdisjoint(D)]
    for a in H: H.nodes[a]['port']=a in eligible
    autos=list(nx.algorithms.isomorphism.GraphMatcher(
        H,H,node_match=lambda a,b:a['port']==b['port']).isomorphisms_iter())
    def images(w):
        return {canon(tuple(g[a] for a in w)) for g in autos}
    def project(w):
        w=[a for a in w if a in eligible]
        if len(set(w))<2: return tuple(w[:1])
        return canon(tuple(a for i,a in enumerate(w) if a!=w[i-1]))

    # A face of a 2-connected block is a simple cycle. Adding a hub adjacent
    # to its vertices must preserve planarity. Necessity alone is sufficient:
    # enumerate a superset and verify any purported hit on the actual graph.
    blocks=[H.subgraph(B).copy() for B in nx.biconnected_components(H)]
    at=defaultdict(list)
    cycles=[]
    for i,B in enumerate(blocks):
        for v in B: at[v].append(i)
        if len(B)==2:
            cycles.append([tuple(sorted(B))])
            continue
        possibles=set()
        def visit(w):
            for z in B[w[-1]]:
                if z==w[0] and len(w)>=3:
                    possibles.add(canon(w))
                elif z>w[0] and z not in w:
                    visit(w+(z,))
        for v in B: visit((v,))
        C=[]
        for w in possibles:
            K=B.copy()
            K.add_edges_from((-1,z) for z in w)
            if nx.check_planarity(K)[0]: C.append(w)
        cycles.append(C)

    # Root the block-cut tree at any block meeting the face. At every visible
    # cutvertex, insert excursions into all child blocks, in all orders. Blocks
    # hidden from an actual face can be inserted too: the actual endpoint order
    # is then a cyclic subsequence, so this cannot discard a planar join.
    @lru_cache(None)
    def expand(i,parent):
        result=set()
        for w in cycles[i]:
            if parent!=-1 and parent not in w: continue
            for q in (w,w[::-1]):
                if parent!=-1:
                    k=q.index(parent)
                    q=q[k:]+q[:k]
                options=[]
                for v in q:
                    kids=[j for j in at[v] if j!=i] if v!=parent else []
                    opts=set()
                    for ks in permutations(kids):
                        for paths in product(*(expand(j,v) for j in ks)):
                            opts.add((v,)+sum(paths,()))
                    options.append(opts)
                for parts in product(*options):
                    seq=sum(parts,())
                    result.add(seq if parent==-1 else seq[1:]+(parent,))
        return result

    raw={project(w) for i in range(len(blocks)) for w in expand(i,-1)}
    raw={w for w in raw if all(s.intersection(w) for s in F)}
    reps=sorted({min(images(w)) for w in raw},key=lambda w:(-len(w),w))
    oldimgs=images(project(W))
    maximal=[]
    larger=set()
    for w in reps:
        if not any(sub(w,v) for v in larger):
            maximal.append((w,any(sub(w,v) for v in oldimgs)))
            larger.update(images(w))
    assert any(sub(project(W),v) for v in larger)
    return H,F,maximal

AD=[(x,) for x in (0,1,2,4,5,6,7,8)]
BD=[(0,1),(0,4),(0,7),(1,2),(2,3),(2,6),(2,8),
    (4,5),(4,6),(5,6),(5,9),(7,8),(7,9),(8,9)]
A={d:patch(d) for d in AD}
B={d:patch(d) for d in BD}
for name,X in [('L',A),('R',B)]:
    print(name,'(deletion, maximal orders, not covered by inherited order):',
          [(d,len(p[2]),sum(not old for _,old in p[2])) for d,p in X.items()],flush=True)

def minimal(F,U):
    traces={s.intersection(U) for s in F}
    return sorted((s for s in traces if not any(t<s for t in traces)),
                  key=lambda s:(len(s),sorted(s)))

def check(dl,dr,U,V,stage):
    H,F,_=A[dl]
    J,G5,_=B[dr]
    T,S=minimal(F,U),minimal(G5,V)
    aa,bb=sorted(set(U)),sorted(set(V))
    E={e:i for i,e in enumerate(product(aa,bb),1)}
    cl=[[E[a,b] for a in t for b in s] for t in T for s in S]
    for a,c in combinations(aa,2):
        if H[a].keys() & H[c].keys():
            cl.extend([-E[a,b],-E[c,b]] for b in bb)
    for b,d in combinations(bb,2):
        if J[b].keys() & J[d].keys():
            cl.extend([-E[a,b],-E[a,d]] for a in aa)
    for a,c in H.subgraph(aa).edges:
        for b,d in J.subgraph(bb).edges:
            cl.extend(([-E[a,b],-E[c,d]],[-E[a,d],-E[c,b]]))
    n=len(V)
    last=len(E)
    occ=defaultdict(list)
    if stage==-1:
        # Simultaneously allow every cyclic seam.
        h=[]
        for i in range(len(U)+1):
            row=list(range(last+1,last+2*n+1)); last+=2*n
            h.append(row); cl.append([row[0]])
            cl.extend([-row[j+1],row[j]] for j in range(2*n-1))
        for i in range(len(U)):
            cl.extend([-x,y] for x,y in zip(h[i],h[i+1]))
        cl.extend(([-h[0][n]],[h[-1][n]]))
        for j in range(n+1,2*n):
            x,y=h[-1][j],h[0][j-n]
            cl.extend(([-x,y],[x,-y]))
        for i,a in enumerate(U):
            for j,b in enumerate(V+V):
                last+=1; z=last; occ[a,b].append(z)
                cl.append([-z,h[i+1][j]])
                if j+1<2*n: cl.append([-z,-h[i][j+1]])
        cl.extend([-x]+occ[e] for e,x in E.items())
    else:
        V=V[stage:]+V[:stage]+(V[stage],)
        for i,a in enumerate(U):
            for j,b in enumerate(V): occ[a,b].append((i,j))
        cell={}
        for e,ps in occ.items():
            if len(ps)==1: cell[ps[0]]=E[e]
            else:
                for p in ps:
                    last+=1; cell[p]=last; cl.append([-last,E[e]])
                cl.append([-E[e]]+[cell[p] for p in ps])
        for i,k in combinations(range(len(U)),2):
            for j,l in combinations(range(len(V)),2):
                cl.append([-cell[i,l],-cell[k,j]])

    with Solver(name='g4',bootstrap_with=cl) as sol:
        while True:
            sol.conf_budget(1400 if stage==-1 else 18000)
            sat=sol.solve_limited()
            if sat is not True: return 'UNSAT' if sat is False else 'OPEN'
            vals=set(sol.get_model())
            cross={e for e,x in E.items() if x in vals}
            bad=[]
            for a,c in combinations(aa,2):
                ns=[b for b in bb if (a,b) in cross and (c,b) in cross]
                for b,d in combinations(ns,2):
                    bad.append([-E[a,b],-E[c,b],-E[a,d],-E[c,d]])
            if bad:
                for q in bad: sol.add_clause(q)
                continue
            G=nx.compose(H,nx.relabel_nodes(J,lambda v:v+16))
            G.add_edges_from((a,b+16) for a,b in cross)
            ok,r=nx.check_planarity(G)
            if not ok:
                sol.add_clause([-E[e] for e in cross])
                continue
            r.check_structure()
            I=max(nx.find_cliques(nx.complement(G)),key=len)
            assert len(G)==29 and len(I)<=9
            assert max(len(set(G[u])&set(G[v])) for u,v in combinations(G,2))<=1
            print('HIT deletions',dl,dr,'cross before offset 16',sorted(cross),
                  'alpha',len(I),'independent set',I,'rotation',r.get_data(),flush=True)
            return 'HIT'

start=monotonic()
todo=[]
oldcount=0
for dl,dr in product(AD,BD):
    for (U,oldU),(V,oldV) in product(A[dl][2],B[dr][2]):
        if oldU and oldV: oldcount+=1
        else:
            for v in (V,V[::-1]): todo.append((dl,dr,U,v))
print('inherited maximal-order pairs covered previously:',oldcount,
      'additional oriented pairs:',len(todo),flush=True)
pending=[]
for i,args in enumerate(todo):
    ans=check(*args,-1) if monotonic()-start<225 else 'OPEN'
    if ans=='HIT': raise SystemExit
    if ans=='OPEN': pending.append(i)
print('additional oriented pairs excluded at first pass:',len(todo)-len(pending),
      'remaining:',len(pending),flush=True)
opens=[]
for i in pending:
    args=todo[i]
    ks=[]
    for k in range(len(args[3])):
        ans=check(*args,k) if monotonic()-start<245 else 'OPEN'
        if ans=='HIT': raise SystemExit
        if ans=='OPEN': ks.append(k)
    if ks: opens.append((i,ks))
print('unresolved oriented pairs:',len(opens),'fixed seams:',sum(len(k) for _,k in opens),
      'elapsed:',round(monotonic()-start,1),flush=True)
for i,ks in opens[:30]: print('OPEN',todo[i],ks)
```
