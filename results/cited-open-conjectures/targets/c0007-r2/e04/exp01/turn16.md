```python
from itertools import combinations as C, permutations, combinations_with_replacement as CW
from collections import Counter, defaultdict
from functools import cache
from time import monotonic
from threading import Timer
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Focus on 212 red edges: exactly one vertex z has blue degree 8;
# all other 24 have blue degree 7. Root so that z is a MULTIPLE outsider.
# Indeed N_B(z) has 8 regular vertices and contains a red pair u,v
# (otherwise blue K6). Their common red neighbourhood has >=9 vertices,
# excludes z, and contains a red edge. These four regular vertices work.
#
# For ANY regular red pair with an 11-side X, the external blue degrees
# of its members are d_R,X(x)-3+1[x=z]. If xy is a regular red edge of X,
# the two external rows must together hit >=3 of the 14 outside vertices:
# otherwise xy has >=12 common red neighbours. As previously established,
# a regular red pair cannot have 12 common red neighbours. In particular
# d_X(x)+d_X(y)>=9. Enumerate all rooted local red graphs satisfying these
# tests BEFORE asking SAT for completion. Link six local catalogues by
# their actual shared edge variables, not just by their edge totals.

ts={
3:"111122223444458888acf",4:"111122223444458888ade",
7:"111122223444458889ace",8:"11112222344445888aacd",
9:"111122223444478889acc",11:"11112222344445889aacc",
14:"11112222344455888aacc",15:"111122223444568889acc",
17:"111122224445568889aac"}
ts={i:tuple(int(c,16) for c in s) for i,s in ts.items()}
V=range(25); P=list(C(V,2)); eid={v:i+1 for i,v in enumerate(P)}
def e(i,j): return eid[min(i,j),max(i,j)]
images={}
for ti,t in ts.items():
    for perm in permutations(range(4)):
        mp=[sum(1<<perm[j] for j in range(4) if m>>j&1) for m in range(16)]
        images[tuple(sorted(mp[m] for m in t))]=ti

# This minimum is over roots for which z is a multiple outsider ONLY.
def permitted(sig,ti,zmask):
    return images.get(sig,-1)>=(ti if zmask.bit_count()>=2 else 0)

def bounded(s,secs):
    clock=Timer(secs,s.interrupt); clock.start()
    try: return s.solve_limited(expect_interrupt=True)
    finally: clock.cancel(); clock.join(); s.clear_interrupt()

@cache
def orderable(N):
    n=len(N); full=(1<<n)-1
    order=[]; before=[0]*n; outer=[0]*n
    def dfs(S,later,union,forbid):
        if S==full: return True
        cand=full&~(S|forbid)
        while cand:
            b=cand&-cand; cand-=b; v=b.bit_length()-1
            eligible=later&N[v]; ban=forbid
            if eligible:
                c=next(w for w in reversed(order) if eligible>>w&1)
                m=before[c]&N[v]
                while m:
                    q=m&-m; m-=q
                    ban |=outer[q.bit_length()-1]
            before[v]=S; outer[v]=union&N[v]
            order.append(v)
            if dfs(S|b,later|(S&N[v]),union|N[v],ban):
                order.pop(); return True
            order.pop()
        return False
    return dfs(0,0,0,0)

# Generate unordered 11-side cores by deleting red edges from all maximal
# triangle-free hosts on 11 vertices with alpha<=5. At any retained core
# there is at most one exceptional vertex. The degree-sum obstruction is
# monotone under further deletion for surviving red edges but is NOT used
# to prune ancestors: only low edge count/low degrees prune the recursion.
def hosts(n):
    gs=[nx.empty_graph(1)]
    for k in range(1,n):
        buckets=defaultdict(list)
        for g in gs:
            A=[sum(1<<w for w in g[v]) for v in range(k)]
            aut=list(GraphMatcher(g,g).isomorphisms_iter()); seen=set()
            for s in range(1,1<<k):
                if s in seen: continue
                q=[v for v in range(k) if s>>v&1]
                seen.update(sum(1<<p[v] for v in q) for p in aut)
                if any(not (a&s) for v,a in enumerate(A) if not s>>v&1): continue
                B=[(a&~s)|(1<<k) if s>>v&1 else a for v,a in enumerate(A)]+[s]
                if max(x.bit_count() for x in B)>5: continue
                if any(not (B[u]>>v&1 or B[u]&B[v]) for u,v in C(range(k+1),2)): continue
                if any(all(not (B[u]>>v&1) for u,v in C(T,2)) for T in C(range(k+1),6)): continue
                h=nx.empty_graph(k+1)
                h.add_edges_from((u,v) for u,v in C(range(k+1),2) if B[u]>>v&1)
                key=tuple(sorted(x.bit_count() for x in B))
                if not any(nx.is_isomorphic(h,a) for a in buckets[key]): buckets[key].append(h)
        gs=[h for bucket in buckets.values() for h in bucket]
    return gs

def invariant(g):
    d=dict(g.degree())
    return tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in g))

def eligible(g,z):
    d=dict(g.degree())
    return (all(d[v]-3+(v==z)>=0 for v in g) and
            all(d[i]+d[j]-6+(i==z)+(j==z)>=(2 if z in (i,j) else 3)
                for i,j in g.edges))

def cores():
    pending=hosts(11); seen=defaultdict(list); ok=[]
    while pending:
        g=pending.pop()
        key=invariant(g)
        if any(nx.is_isomorphic(g,h) for h in seen[key]): continue
        seen[key].append(g)
        zs=[z for z in range(-1,11) if eligible(g,z)]
        if zs:
            N=tuple(sum(1<<j for j in g if j!=i and j not in g[i]) for i in range(11))
            if orderable(N): ok.append((g,zs))
        if g.number_of_edges()<=21: continue
        for i,j in list(g.edges):
            h=g.copy(); h.remove_edge(i,j)
            d=list(dict(h.degree()).values())
            if min(d)>=2 and d.count(2)<=1: pending.append(h)
    return ok

start=monotonic()
gs=cores()
print("orderable 11-cores with regular-external degree-sum test, by (red edges, all regular feasible):",
      dict(sorted(Counter((g.number_of_edges(),-1 in zs) for g,zs in gs).items())),
      "sec",round(monotonic()-start,2),flush=True)

# The two interior roots of a common-red side are distinguished. Their
# adjacencies give three outsider classes, so an isomorphism just permutes
# within the three classes. No constraint at all on the eventual total order.
@cache
def side_table(s1,s2,sd,zgroup):
    n=2+s1+s2+sd
    assert n==11
    local=list(C(range(11),2))
    ans=set()
    for g,zs in gs:
        for u,v in permutations(g,2):
            if v not in g[u]: continue
            groups=[[],[],[]]
            for w in g:
                if w not in (u,v):
                    m=int(w not in g[u])+2*int(w not in g[v])
                    assert m
                    groups[m-1].append(w)
            if tuple(map(len,groups))!=(s1,s2,sd): continue
            if zgroup==-1 and -1 not in zs: continue
            if zgroup>=0 and not set(groups[zgroup])&set(zs): continue
            for A in permutations(groups[0]):
                for B in permutations(groups[1]):
                    for D in permutations(groups[2]):
                        if zgroup>=0 and (A,B,D)[zgroup][0] not in zs: continue
                        order=(u,v)+A+B+D
                        ans.add(sum(1<<j for j,(a,b) in enumerate(local)
                                    if order[b] not in g[order[a]]))
    return sorted(ans)

def formula(ti,zm):
    t=(0,)*4+ts[ti]; z=t.index(zm)
    fixed={}
    for i,j in P:
        if i<4: fixed[e(i,j)]=j>=4 and bool(t[j]>>i&1)
        elif t[i]==t[j] and t[i].bit_count()==1: fixed[e(i,j)]=True
    p=IDPool(start_from=301); F=[]
    def emit(ls):
        a=[]
        for q in ls:
            if abs(q) not in fixed: a.append(q)
            elif fixed[abs(q)]==(q>0): return
        F.append(a)
    def bound(ls,k):
        free=[q for q in ls if abs(q) not in fixed]
        k-=sum(fixed[abs(q)]==(q>0) for q in ls if abs(q) in fixed)
        if k<0: F.append([])
        elif k<len(free): F.extend(CardEnc.atmost(free,k,vpool=p,encoding=EncType.seqcounter).clauses)
    for i in V:
        ls=[e(i,j) for j in V if i!=j]
        d=7+(i==z); bound(ls,d); bound([-q for q in ls],24-d)
    for T in C(V,5): emit([e(i,j) for i,j in C(T,2)])
    sizes=[]
    for a,b in C(range(4),2):
        A,B=1<<a,1<<b
        groups=[sorted([i for i in range(4,25) if t[i]==m],key=lambda i:(i!=z,i))
                for m in (A,B,A|B)]
        U=[a,b]+sum(groups,[])
        if len(U)==11:
            zg=next((k for k,L in enumerate(groups) if z in L),-1)
            tab=side_table(*map(len,groups),zg)
            sizes.append(len(tab))
            if not tab: return None,None,None,None,sizes
            es=[e(i,j) for i,j in C(U,2)]
            varying=[(k,q) for k,q in enumerate(es) if q not in fixed]
            sels=[p.id() for _ in tab]
            F.append(sels)
            for s,m in zip(sels,tab):
                for k,q in varying: F.append([-s,q if m>>k&1 else -q])
            for k,q in varying:
                F.append([-q]+[s for s,m in zip(sels,tab) if m>>k&1])
                F.append([q]+[s for s,m in zip(sels,tab) if not m>>k&1])
        else:
            assert len(U)<=10
            for i in U: bound([-e(i,j) for j in U if j!=i],5)
            bound([e(i,j) for i,j in C(U,2)],4*len(U)-10)

    # Regular singleton replacements give exact row tables.
    for x in range(4,25):
        if t[x].bit_count()!=1: continue
        i=t[x].bit_length()-1
        free=[y for y in V if y!=x and e(x,y) not in fixed]
        yes={y for y in V if y!=x and fixed.get(e(x,y),False)}
        roots=list(range(4)); roots[i]=x
        out=[y for y in V if y not in roots]
        old={y:(0 if y<4 else t[y]&~(1<<i)) for y in out}
        sels=[]
        for sub in C(free,7-len(yes)):
            N=yes.union(sub)
            f=lambda y:old[y]|(int(y in N)<<i)
            if permitted(tuple(sorted(map(f,out))),ti,f(z)):
                q=p.id(); sels.append(q)
                for y in sub: F.append([-q,e(x,y)])
        F.append(sels)

    # Cardinality of common blue neighbours of regular red pairs <=2.
    for i,j in P:
        if z in (i,j) or fixed.get(e(i,j),False): continue
        ls=[]
        for w in V:
            if w in (i,j): continue
            a,b=e(i,w),e(j,w)
            if fixed.get(a,True) is False or fixed.get(b,True) is False: continue
            if fixed.get(a,False): ls.append(b)
            elif fixed.get(b,False): ls.append(a)
            else:
                q=p.id(); F.append([-a,-b,q]); ls.append(q)
        free=[q for q in ls if q not in fixed]
        k=2-sum(fixed.get(q,False) for q in ls)
        if k<0: emit([e(i,j)])
        elif k<len(free):
            for cl in CardEnc.atmost(free,k,vpool=p,encoding=EncType.seqcounter).clauses:
                emit([e(i,j)]+cl)

    for i in range(4,24):
        j=i+1
        if t[i]!=t[j] or z in (i,j): continue
        prev=[]
        for w in V:
            if w in (i,j): continue
            a,b=e(i,w),e(j,w)
            if a in fixed and b in fixed and fixed[a]==fixed[b]: continue
            q=p.id()
            for cl in (prev+[-a,b],prev+[a,b,q],prev+[-a,-b,q]): emit(cl)
            prev=[-q]
    return F,fixed,z,t,sizes

tasks=[(ti,m) for ti in sorted(ts,reverse=True) if ti!=17
       for m in sorted(set(ts[ti])) if m.bit_count()>1]
# Include 17 as well: minimum with the z-multiple restriction need not
# equal the unrestricted minimum ruled out in the earlier computation.
tasks += [(17,m) for m in sorted(set(ts[17])) if m.bit_count()>1]
res=Counter()
for j,(ti,m) in enumerate(tasks):
    if monotonic()-start>267: break
    F,fixed,z,t,sizes=formula(ti,m)
    if F is None:
        res[ti,'empty table']+=1
        print(ti,hex(m),"empty side table",sizes,flush=True); continue
    deadline=monotonic()+max(.12,min(18,(270-(monotonic()-start))/(len(tasks)-j)))
    cuts=0
    with Solver(name='g4',bootstrap_with=F) as s:
        while monotonic()<deadline:
            r=bounded(s,max(.08,deadline-monotonic()))
            if r is not True:
                label='UNSAT' if r is False else 'unknown'; break
            pos=set(s.get_model())
            blue={q for q in range(1,301) if fixed.get(q,q in pos)}
            assert len(blue)==88
            bad=[]
            for U in C([v for v in V if v!=z],4):
                if any(e(i,j) in blue for i,j in C(U,2)): continue
                f=lambda w:sum(1<<k for k,i in enumerate(U) if e(i,w) in blue)
                if not permitted(tuple(sorted(f(w) for w in V if w not in U)),ti,f(z)):
                    bad.append([-e(i,w) for i in U for w in V if w not in U
                                and e(i,w) in blue and e(i,w) not in fixed])
            if bad: s.append_formula(bad); cuts+=len(bad); continue
            label='unordered survivor'
            print("unordered sample only",hex(sum(1<<(q-1) for q in range(1,301) if q not in blue)),flush=True)
            break
        else: label='unknown'
    res[ti,label]+=1
    print(ti,hex(m),"11-side table sizes",sizes,label,"cuts",cuts,flush=True)
print("212-red minimum-template / exceptional-mask coverage",dict(sorted(res.items())),
      "untried",len(tasks)-sum(res.values()),"seconds",round(monotonic()-start,2))
```
