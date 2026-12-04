```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations, product
from collections import Counter, defaultdict
from functools import cache
from time import monotonic
from threading import Timer
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Complete the 211-red opposite-11-side tests. The three remaining vertices
# are individually labelled, with all eight colourings of their triangle.
# Then propagate the resulting exclusions to single-11-side templates.
start=monotonic()
ts={i:tuple(int(c,16) for c in s) for i,s in {
3:"111122223444458888acf",4:"111122223444458888ade",7:"111122223444458889ace",
8:"11112222344445888aacd",9:"111122223444478889acc",11:"11112222344445889aacc",
14:"11112222344455888aacc",15:"111122223444568889acc",17:"111122224445568889aac"
}.items()}
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def hosts():
    gs=[nx.empty_graph(1)]
    for k in range(1,11):
        buckets=defaultdict(list)
        for g in gs:
            N=[sum(1<<j for j in g[i]) for i in range(k)]
            aut=list(GraphMatcher(g,g).isomorphisms_iter()); seen=set()
            for s in range(1,1<<k):
                if s in seen: continue
                q=list(bits(s))
                seen.update(sum(1<<p[i] for i in q) for p in aut)
                if any(not (a&s) for i,a in enumerate(N) if not s>>i&1): continue
                B=[(a&~s)|(1<<k) if s>>i&1 else a for i,a in enumerate(N)]+[s]
                if max(a.bit_count() for a in B)>5: continue
                if any(not (B[i]>>j&1 or B[i]&B[j]) for i,j in C(range(k+1),2)):continue
                if any(all(not (B[i]>>j&1) for i,j in C(T,2)) for T in C(range(k+1),6)):continue
                h=nx.empty_graph(k+1)
                h.add_edges_from((i,j) for i,j in C(range(k+1),2) if B[i]>>j&1)
                key=tuple(sorted(a.bit_count() for a in B))
                if not any(nx.is_isomorphic(h,v) for v in buckets[key]): buckets[key].append(h)
        gs=[h for bucket in buckets.values() for h in bucket]
    return gs

V=range(11); full=2047
def orderable(N,g):
    aut=[tuple(p[i] for i in V) for p in GraphMatcher(g,g).isomorphisms_iter()]
    order=[]; before=[0]*11; outer=[0]*11
    def dfs(S,later,union,forbid,stab):
        if S==full: return True
        cand=full&~(S|forbid)
        while cand:
            b=cand&-cand; v=b.bit_length()-1
            if len(stab)>1:
                cand &= ~sum(1<<w for w in {p[v] for p in stab})
                sub=[p for p in stab if p[v]==v]
            else: cand-=b; sub=stab
            m=later&N[v]; ban=forbid
            if m:
                c=next(w for w in reversed(order) if m>>w&1)
                for u in bits(before[c]&N[v]): ban|=outer[u]
            before[v]=S; outer[v]=union&N[v]; order.append(v)
            if dfs(S|b,later|(S&N[v]),union|N[v],ban,sub): return True
            order.pop()
        return False
    return dfs(0,0,0,0,aut)

def code(ds): return sum(1<<(4*d) for d in ds)
def sig(a,b,c): return (min(a,b),max(a,b),c)

S=[]; projections=defaultdict(set)
def marked():
    pending=hosts(); seen=defaultdict(list)
    while pending:
        g=pending.pop()
        d=tuple(g.degree(i) for i in V)
        key=tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in V))
        if any(nx.is_isomorphic(g,h) for h in seen[key]): continue
        seen[key].append(g)
        E=list(g.edges)
        if len(E)>21:
            for i,j in E:
                if sum(max(0,3-d[v]+int(v in (i,j))) for v in V)>3:continue
                h=g.copy(); h.remove_edge(i,j); pending.append(h)
        if len(E)>26: continue
        N=tuple(sum(1<<j for j in g[i]) for i in V)
        ok=None; aut=None; visited=set()
        for D in (0,1,2,3):
            for Q in CW(V,D):
                if Q in visited: continue
                ds=tuple(Q.count(i) for i in V)
                w=tuple(d[i]-3+ds[i] for i in V)
                if min(w)<0 or any(w[i]+w[j]<(2 if ds[i] or ds[j] else 4 if D==3 else 3)
                                   for i,j in E):continue
                if ok is None: ok=orderable(tuple(full^(1<<i)^N[i] for i in V),g)
                if not ok: break
                assert D>0
                if aut is None: aut=list(GraphMatcher(g,g).isomorphisms_iter())
                visited.update(tuple(sorted(p[v] for v in Q)) for p in aut)
                stab=[p for p in aut if tuple(sorted(p[v] for v in Q))==Q]
                pr=set(); done=set()
                for u,v in permutations(V,2):
                    if v not in g[u] or ds[u] or ds[v] or (u,v) in done: continue
                    done.update((p[u],p[v]) for p in stab)
                    if D<=2: S.append((N,ds,w,u,v))
                    a,b,c=(code(ds[i] for i in bits(m)) for m in
                           (N[u]^(1<<v),N[v]^(1<<u),full&~(N[u]|N[v])))
                    # The opposite common-red set is exactly the 14 outside
                    # vertices minus the external blue union of u and v.
                    pr.add((sig(a,b,c),14-w[u]-w[v],10 if D==3 else 11))
                if pr: projections[code(ds)].add(frozenset(pr))
marked()
print("rooted sides",dict(Counter(sum(x[1]) for x in S)),
      "projection families",sum(map(len,projections.values())),flush=True)

@cache
def column(i,f):
    N,ds,w,u,v=S[i]; roots=(1<<u)|(1<<v)
    fixed=((f&1)<<u)|((f>>1)<<v)
    cap=tuple(0 if q in (u,v) else w[q] for q in V)
    @cache
    def alpha(T):
        if not T:return 0
        b=T&-T
        return max(alpha(T-b),1+alpha((T-b)&~N[b.bit_length()-1]))
    @cache
    def matching(T):
        if not T:return 0
        b=T&-T; U=T-b
        return max([matching(U)]+[1+matching(U^(1<<j)) for j in bits(N[b.bit_length()-1]&U)])
    out=defaultdict(list)
    E=[(a,b) for a,b in C(V,2) if N[a]>>b&1]
    tight=[(1<<a)|(1<<b) for a,b in E if w[a]+w[b]==(2 if ds[a] or ds[b] else 3)]
    for m in range(2048):
        if m&roots!=fixed or any(w[x]==0 for x in bits(m)):continue
        if any(m&r==r for r in tight) or alpha(m)>=5:continue
        R=full^m; forced=0
        for a in bits(R&roots): forced|=N[a]&R
        if forced&roots:continue
        free=R&~(forced|roots)
        tau=forced.bit_count()+free.bit_count()-alpha(free)
        limit=min((cap[a]+cap[b] for a,b in E if R>>a&1 and R>>b&1),default=100)
        # Each forced vertex has a zero-cross root as its red partner.
        # Its row must cover the opposite red edges on its own. Disjoint
        # matched edges in the remaining vertices give additional demands.
        pack=forced.bit_count()+matching(free)
        out[m.bit_count(),tau,limit,pack].append(m)
    return dict(out)

def spec(t,I,Z):
    a,b=I
    return (1+t.count(1<<b),1+t.count(1<<a),
            tuple(((z>>a)&1)+2*((z>>b)&1) for z in Z))
@cache
def sidecases(sp):
    a,b,flags=sp
    return tuple(i for i,(N,ds,w,u,v) in enumerate(S)
                 if N[u].bit_count()==a and N[v].bit_count()==b
                 and sum(bool(f&1) for f in flags)==w[u] and sum(bool(f&2) for f in flags)==w[v])
@cache
def cols(i,fx,j,fy,d,c):
    out=[]
    for (a,tx,ux,px),ms in column(i,fx).items():
        for (b,ty,uy,py),ns in column(j,fy).items():
            if a+b==d and tx<=uy and ty<=ux and max(px*ty,py*tx)<=c:
                out.append((a,tuple(ms),tuple(ns),tx,ty))
    return tuple(out)

# Compute exact remaining cross degrees of every row after three attachments.
# For each leftover vertex z, these degrees have to cover the opposite
# red-to-z edges. These tests are made BEFORE selecting cross edges.
@cache
def compatible(i,L,M,T,tx,ty,tz):
    N,ds,w,u,v=S[i]
    E=[(a,b) for a,b in C(V,2) if N[a]>>b&1]
    good=[]
    for x,y,z in product(L,M,T):
        rest=tuple(w[a]-((x>>a)&1)-((y>>a)&1)-((z>>a)&1) for a in V)
        if min(rest)<0 or rest[u] or rest[v]:continue
        ok=True
        for a,b in E:
            ab=(1<<a)|(1<<b)
            if rest[a]+rest[b]+sum(bool(m&ab) for m in (x,y,z)) < (2 if ds[a] or ds[b] else 3):
                ok=False; break
            if any(not m&ab and rest[a]+rest[b]<t for m,t in ((x,tx),(y,ty),(z,tz))):
                ok=False; break
        if ok: good.append((x,y,z))
    return tuple(good)

tasks=defaultdict(list); budget=Counter(); splits=set()
for ti,t in ts.items():
    for A in [(0,1),(0,2),(0,3)]:
        B=tuple(sorted(set(range(4))-set(A))); k=sum(1<<a for a in A)
        if sum(not (m&~k) for m in t)!=9 or sum(not (m&k) for m in t)!=9:continue
        if ti in splits:continue  # one exhaustive split suffices for this template
        splits.add(ti)
        Z=tuple(m for m in t if m&k and m&~k)
        sx,sy=spec(t,A,Z),spec(t,B,Z)
        for i,j in product(sidecases(sx),sidecases(sy)):
            wx,wy=S[i][2],S[j][2]
            dz=3-sum(S[i][1])-sum(S[j][1])
            if dz<0:continue
            for zz in CW(range(3),dz):
                for h in range(8):
                    deg=tuple(7+zz.count(q)-sum(1 for g,p in enumerate(C(range(3),2))
                               if q in p and h>>g&1) for q in range(3))
                    twice=sum(wx)+sum(wy)-sum(deg)
                    if twice<0 or twice%2:continue
                    c=twice//2; budget[ti]+=1
                    ll=[cols(i,sx[2][q],j,sy[2][q],deg[q],c) for q in range(3)]
                    if not all(ll):continue
                    for l in product(*ll):
                        if sum(r[0] for r in l)!=sum(wx)-c:continue
                        left=compatible(i,*(r[1] for r in l),*(r[4] for r in l))
                        if not left:continue
                        right=compatible(j,*(r[2] for r in l),*(r[3] for r in l))
                        if right:tasks[ti].append((i,j,h,zz,left,right))
        print("template",ti,"budget cases",budget[ti],"compatible attachment tables",
              len(tasks[ti]),"pairs of attachment triples",sum(len(l)*len(r)
              for _,_,_,_,l,r in tasks[ti]),"seconds",round(monotonic()-start,1),flush=True)

W=range(25); P=list(C(W,2)); ID={p:k+1 for k,p in enumerate(P)}
def e(a,b):return ID[min(a,b),max(a,b)]
def timed(s,secs):
    clock=Timer(secs,s.interrupt); clock.start()
    try:return s.solve_limited(expect_interrupt=True)
    finally:clock.cancel(); clock.join(); s.clear_interrupt()

def exact(i,j,h,zz,left,right,sec):
    pool=IDPool(start_from=301); fixed={}; F=[]
    for off,st in ((0,S[i]),(11,S[j])):
        N,ds,w,u,v=st
        for a,b in C(V,2):fixed[e(off+a,off+b)]=not (N[a]>>b&1)
        for a in (u,v):
            for b in V:fixed[e(off+a,11-off+b)]=False
    for g,(a,b) in enumerate(C(range(3),2)):fixed[e(22+a,22+b)]=bool(h>>g&1)
    def emit(ls):
        a=[]
        for q in ls:
            if abs(q) not in fixed:a.append(q)
            elif bool(fixed[abs(q)])==(q>0):return
        F.append(a)
    for off,rows in ((0,left),(11,right)):
        rows=set(rows); sel=[pool.id() for _ in rows]; F.append(sel)
        for q,t in zip(sel,rows):
            for g,m in enumerate(t):
                for a in V:emit([-q,e(off+a,22+g) if m>>a&1 else -e(off+a,22+g)])
    ds=S[i][1]+S[j][1]+tuple(zz.count(v) for v in range(3))
    for a in W:
        es=[e(a,b) for b in W if b!=a]
        d=7+ds[a]-sum(fixed.get(q,False) for q in es)
        free=[q for q in es if q not in fixed]
        if not 0<=d<=len(free):return 'UNSAT-degree'
        if free:F.extend(CardEnc.equals(free,d,vpool=pool,encoding=EncType.seqcounter).clauses)
    # Triangle-free side cores allow at most two vertices per side of a red K5.
    for a in range(3):
        for b in range(3):
            for X in C(V,a):
                if a==2 and not S[i][0][X[0]]>>X[1]&1:continue
                for Y in C(V,b):
                    if b==2 and not S[j][0][Y[0]]>>Y[1]&1:continue
                    for Z in C(range(22,25),5-a-b):
                        T=X+tuple(11+y for y in Y)+Z
                        emit([e(c,d) for c,d in C(T,2)])
    with Solver(name='g4',bootstrap_with=F) as s:
        tm=monotonic()
        ans=timed(s,max(.05,sec/2))
        if ans is False:return 'UNSAT-graph'
        # Exact joint total order, never imposing a consecutive shore.
        F.clear()
        order={e(a,b):pool.id() for a,b in P}
        def lt(a,b): return order[e(a,b)] if a<b else -order[e(a,b)]
        for a,b,c in C(W,3):
            emit([-lt(a,b),-lt(b,c),lt(a,c)]);emit([lt(a,b),lt(b,c),-lt(a,c)])
        R={(l,q):pool.id() for q in order if fixed.get(q,True) for l in (1,2,3)}
        for v in W:
            nb=[w for w in W if w!=v and fixed.get(e(v,w),True)]
            for a,b in permutations(nb,2):
                x,y=e(v,a),e(v,b)
                for l in (1,2,3,4):
                    Q=[-lt(a,b),-lt(b,v)] if l%2 else [-lt(v,b),-lt(b,a)]
                    emit(Q+[-x if l==1 else -R[l-1,x],-y]+([R[l,y]] if l<4 else []))
        s.append_formula(F)
        ans=timed(s,max(.05,sec-(monotonic()-tm)))
        if ans is False:return 'UNSAT-order'
        if ans is None:return 'unknown'
        pos=set(s.get_model())
        O=sorted(W,key=lambda b:sum(lt(a,b) in pos for a in W if a!=b))
        red={q for q in P if not fixed.get(e(O[q[0]],O[q[1]]),e(O[q[0]],O[q[1]]) in pos)}
        k5=sum(all(p in red for p in C(T,2)) for T in C(W,5))
        ap=sum(all(p not in red for p in ((a,f),(b,f),(b,g),(c,g),(c,d)))
               for a,b,c,d,g,f in C(W,6))
        assert len(red)==211 and k5==ap==0 and max(sum(v in q for q in red) for v in W)==17
        print("WITNESS",hex(sum(1<<k for k,q in enumerate(P) if q in red)),
              "red edges",len(red),"red K5",k5,"blue AP6",ap,flush=True)
        raise SystemExit

count=sum(map(len,tasks.values())); outcomes=defaultdict(Counter); finished=0
for ti in sorted(splits,key=lambda i:len(tasks[i])):
    for case in tasks[ti]:
        remaining=265-(monotonic()-start)
        if remaining<.4:break
        label=exact(*case,min(40,max(.15,remaining/(count-finished))))
        outcomes[ti][label]+=1; finished+=1
    print("full graph/order",ti,dict(outcomes[ti]),"untried",
          len(tasks[ti])-sum(outcomes[ti].values()),flush=True)
dead={ti for ti in splits if sum(outcomes[ti].values())==len(tasks[ti]) and not outcomes[ti]['unknown']}

# Necessary closure on all remaining 11-sides, keeping both their deficit
# projections and the allowed size of the opposite side after rerooting.
states={}
for ti,t in ts.items():
    if ti in dead: continue
    for Q in CW(range(21),3):
        d=[Q.count(w) for w in range(21)]
        deco=tuple(sorted(zip(t,d)))
        if (ti,deco) in states: continue
        req=[]
        for a,b in C(range(4),2):
            c,f=sorted(set(range(4))-{a,b}); mask=(1<<a)|(1<<b)
            X=[w for w in range(21) if not t[w]&~mask]
            if len(X)!=9:continue
            opp=2+sum(not m&mask for m in t)
            ls=[code(d[w] for w in X if t[w]==m) for m in (1<<a,1<<b,mask)]
            rest=[code(d[w] for w in range(21) if (t[w]>>c&1)+2*(t[w]>>f&1)==v)
                  for v in (1,2,3)]
            req.append(((sum(ls)+2,sig(*rest)),sig(*ls),opp))
        states[ti,deco]=req
while states:
    targets=defaultdict(set)
    for req in states.values():
        for ctx,s,n in req:targets[ctx].add((s,n))
    support={}
    for ctx,T in targets.items():
        good=set()
        for R in projections[ctx[0]]:
            groups=[{(s,n) for n in range(lo,hi+1) if (s,n) in T} for s,lo,hi in R]
            if all(groups):good.update(set().union(*groups))
        support[ctx]=good
    nxt={k:req for k,req in states.items() if all((s,n) in support[ctx] for ctx,s,n in req)}
    print("211-red closure round",len(states),"->",len(nxt),
          dict(sorted(Counter(k[0] for k in nxt).items())),flush=True)
    if len(nxt)==len(states):break
    states=nxt
print("211-red opposite-11 templates excluded",sorted(dead),"surviving deficit partitions",
      dict(Counter(tuple(sorted((d for _,d in t if d),reverse=True)) for ti,t in states)),
      "seconds",round(monotonic()-start,2))
```
