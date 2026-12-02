```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Final robustness check: allow cross-edges at ANY retained vertices, not
# just the original exposed ports. Still use precisely the same two punctures.
start = monotonic()
P = nx.Graph()
for i in range(5):
    a,b,c = 3*i+1,3*i+2,3*i+3
    P.add_edges_from([(a,b),(b,c),(c,a),(0,a)])
P.add_edges_from([(2,6),(5,9),(8,2),(3,12),(11,15),(14,3)])
ok, emb = nx.check_planarity(P)
assert ok
seen = set()
faces = [set(emb.traverse_face(u,v,seen)) for u,v in emb.edges if (u,v) not in seen]
five = [frozenset(s) for s in combinations(sorted(P),5)
        if all(not P.has_edge(a,b) for a,b in combinations(s,2))]
assert len(five)==133
autos = list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
def orbitkey(d):
    return min(tuple(sorted(g[a] for a in d)) for g in autos)
def canon(w):
    w = tuple(w)
    return min(q[i:]+q[:i] for q in (w,w[::-1]) for i in range(len(w)))
def sub(s,w):
    if len(s)>len(w): return False
    for q in (w,w[::-1]):
        for i,a in enumerate(q):
            if a!=s[0]: continue
            j=1
            for b in q[i+1:]+q[:i]:
                if j<len(s) and b==s[j]: j+=1
            if j==len(s): return True
    return False

# These are exactly the representatives whose port restrictions were checked
# for arbitrary re-embeddings in turn 4. Transport those results by isomorphism.
AD=[(x,) for x in (0,1,2,4,5,6,7,8)]
BD=[(0,1),(0,4),(0,7),(1,2),(2,3),(2,6),(2,8),
    (4,5),(4,6),(5,6),(5,9),(7,8),(7,9),(8,9)]
oldports=defaultdict(set)
for d in AD+BD:
    D=frozenset(d)
    W=set.union(*(f for f in faces if f&D))-D
    key=orbitkey(d)
    for g in autos:
        if tuple(sorted(g[a] for a in d))==key:
            oldports[key].add(frozenset(g[a] for a in W))

def patch(d):
    H=P.subgraph(set(P)-set(d)).copy()
    assert nx.is_connected(H)
    F=[s for s in five if s.isdisjoint(d)]
    aut=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    covered={frozenset(g[a] for a in W) for W in oldports[d] for g in aut}

    # Every facial walk is a cyclic subsequence of a word generated below.
    # In a 2-connected block it follows a simple cycle admitting a facial
    # hub. At a cutvertex, consecutive excursions into other blocks can be
    # inserted in any order. The hub test need only be necessary.
    blocks=[H.subgraph(B).copy() for B in nx.biconnected_components(H)]
    at=defaultdict(list)
    cycles=[]
    for i,B in enumerate(blocks):
        for v in B: at[v].append(i)
        if len(B)==2:
            cycles.append([tuple(sorted(B))])
            continue
        C=set()
        def visit(w):
            for z in B[w[-1]]:
                if z==w[0] and len(w)>=3: C.add(canon(w))
                elif z>w[0] and z not in w: visit(w+(z,))
        for v in B: visit((v,))
        fac=[]
        for w in C:
            K=B.copy()
            K.add_edges_from((-1,v) for v in w)
            if nx.check_planarity(K)[0]: fac.append(w)
        cycles.append(fac)

    @lru_cache(None)
    def expand(i,parent):
        words=set()
        for w in cycles[i]:
            if parent!=-1 and parent not in w: continue
            for q in (w,w[::-1]):
                if parent!=-1:
                    k=q.index(parent); q=q[k:]+q[:k]
                choices=[]
                for v in q:
                    kids=[j for j in at[v] if j!=i] if v!=parent else []
                    choices.append({(v,)+sum(parts,()) for js in permutations(kids)
                                    for parts in product(*(expand(j,v) for j in js))})
                for parts in product(*choices):
                    t=sum(parts,())
                    words.add(t if parent==-1 else t[1:]+(parent,))
        return words

    def images(w):
        return {canon(tuple(g[v] for v in w)) for g in aut}
    raw={canon(w) for i in range(len(blocks)) for w in expand(i,-1)
         if all(not s.isdisjoint(w) for s in F)}
    reps=sorted({min(images(w)) for w in raw},key=lambda w:(-len(w),w))
    maximal=[]; supers=set()
    for w in reps:
        if any(sub(w,t) for t in supers): continue
        supers.update(images(w))
        traces={s.intersection(w) for s in F}
        mins=tuple(sorted((s for s in traces if not any(t<s for t in traces)),
                          key=lambda s:(len(s),sorted(s))))
        maximal.append((w,mins,any(set(w)<=W for W in covered)))
    return H,maximal

L={d:patch(d) for d in sorted({orbitkey((v,)) for v in P})}
R={d:patch(d) for d in sorted({orbitkey(e) for e in P.edges})}
for name,X in [('L',L),('R',R)]:
    print(name,'(puncture, maximal boundary orders, outside prior coverage):',
          [(d,len(words),sum(not old for _,_,old in words)) for d,(_,words) in X.items()],
          flush=True)

def solve(args,seam):
    dl,dr,U,V,T,S=args
    H,J=L[dl][0],R[dr][0]
    A,B=sorted(set(U)),sorted(set(V))
    E={e:i for i,e in enumerate(product(A,B),1)}
    cl=[[E[a,b] for a in t for b in s] for t in T for s in S]
    for a,c in combinations(A,2):
        if H[a].keys() & H[c].keys(): cl.extend([-E[a,b],-E[c,b]] for b in B)
    for b,d in combinations(B,2):
        if J[b].keys() & J[d].keys(): cl.extend([-E[a,b],-E[a,d]] for a in A)
    for a,c in H.subgraph(A).edges:
        for b,d in J.subgraph(B).edges:
            cl.extend(([-E[a,b],-E[c,d]],[-E[a,d],-E[c,b]]))
    n=len(V); top=len(E); loc=defaultdict(list)
    if seam is None:
        h=[]
        for i in range(len(U)+1):
            row=list(range(top+1,top+2*n+1)); top+=2*n
            h.append(row); cl.append([row[0]])
            cl.extend([-y,x] for x,y in zip(row,row[1:]))
        for prev,nxt in zip(h,h[1:]):
            cl.extend([-x,y] for x,y in zip(prev,nxt))
        cl.extend(([-h[0][n]],[h[-1][n]]))
        for j in range(1,n):
            x,y=h[0][j],h[-1][n+j]
            cl.extend(([-x,y],[x,-y]))
        for i,a in enumerate(U):
            for j,b in enumerate(V+V):
                top+=1; loc[a,b].append(top); cl.append([-top,h[i+1][j]])
                if j+1<2*n: cl.append([-top,-h[i][j+1]])
        cl.extend([-x]+loc[e] for e,x in E.items())
    else:
        W=V[seam:]+V[:seam]+(V[seam],)
        for i,a in enumerate(U):
            for j,b in enumerate(W): loc[a,b].append((i,j))
        cell={}
        for e,ps in loc.items():
            if len(ps)==1: cell[ps[0]]=E[e]
            else:
                for p in ps:
                    top+=1; cell[p]=top; cl.append([-top,E[e]])
                cl.append([-E[e]]+[cell[p] for p in ps])
        for i,k in combinations(range(len(U)),2):
            for j,l in combinations(range(len(W)),2):
                cl.append([-cell[i,l],-cell[k,j]])

    with Solver(name='g4' if seam is None else 'cadical195',bootstrap_with=cl) as sl:
        while True:
            sl.conf_budget(1400 if seam is None else 18000)
            ans=sl.solve_limited()
            if ans is not True: return 'UNSAT' if ans is False else 'OPEN'
            vals=set(sl.get_model())
            cross={e for e,x in E.items() if x in vals}
            bad=False
            for a,c in combinations(A,2):
                ns=[b for b in B if (a,b) in cross and (c,b) in cross]
                for b,d in combinations(ns,2):
                    sl.add_clause([-E[a,b],-E[c,b],-E[a,d],-E[c,d]])
                    bad=True
            if bad: continue
            G=nx.compose(H,nx.relabel_nodes(J,lambda v:v+16))
            G.add_edges_from((a,16+b) for a,b in cross)
            ok,r=nx.check_planarity(G)
            if not ok:
                sl.add_clause([-E[e] for e in cross]); continue
            r.check_structure()
            I=max(nx.find_cliques(nx.complement(G)),key=len)
            assert len(G)==29 and len(I)<=9
            assert max(len(set(G[u])&set(G[v])) for u,v in combinations(G,2))<=1
            print('HIT',dl,dr,'cross edges before right offset 16',sorted(cross),
                  'alpha',len(I),'independent set',I,'rotation',r.get_data(),flush=True)
            return 'HIT'

todo=[]; covered=0
for dl,dr in product(L,R):
    for (U,T,oldL),(V,S,oldR) in product(L[dl][1],R[dr][1]):
        if oldL and oldR: covered+=1
        else:
            for v in (V,V[::-1]): todo.append((dl,dr,U,v,T,S))
todo.sort(key=lambda t:len(t[4])*len(t[5]))
print('Previously covered unoriented boundary-order pairs:',covered,
      'extra oriented pairs:',len(todo),flush=True)
pending=[]
for i,args in enumerate(todo):
    ans=solve(args,None) if monotonic()-start<210 else 'OPEN'
    if ans=='HIT': raise SystemExit
    if ans=='OPEN': pending.append(i)
print('extra pairs ruled out without fixing seam:',len(todo)-len(pending),
      'pending:',len(pending),flush=True)
status=Counter(); unresolved=Counter()
for i in pending:
    args=todo[i]
    for k in range(len(args[3])):
        ans=solve(args,k) if monotonic()-start<255 else 'OPEN'
        if ans=='HIT': raise SystemExit
        status[ans]+=1
        if ans=='OPEN': unresolved[args[:2]]+=1
print('fixed seams:',dict(status),'unresolved by deletion:',dict(unresolved),
      'elapsed:',round(monotonic()-start,1),flush=True)
```
