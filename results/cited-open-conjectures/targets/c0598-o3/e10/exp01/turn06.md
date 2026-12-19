```python
import itertools as I, time, networkx as nx
from collections import Counter, defaultdict
from functools import lru_cache

start=time.monotonic()
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def M(xs): return sum(1<<x for x in xs)
def U(xs):
    a=0
    for x in xs: a|=x
    return a
def ix(x,y):
    if x>y: x,y=y,x
    return y*(y-1)//2+x
@lru_cache(None)
def pairs(n): return tuple((x,y) for y in range(n) for x in range(y))
def code(A,Q):
    return sum(((A[Q[x]]>>Q[y])&1)<<j for j,(x,y) in enumerate(pairs(len(Q))))
@lru_cache(None)
def col(n,j):
    k=1<<j
    s=((1<<k)-1)<<k
    for a in range(j+1,n): s|=s<<(1<<a)
    return s
@lru_cache(12000)
def pat(n,Q,p):
    s=(1<<(1<<n))-1
    for j,x in enumerate(Q): s &= col(n,x) if p>>j&1 else ~col(n,x)
    return s
one=defaultdict(set)
two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
paths=set()
for p in I.permutations(range(6)):
    if p[0]>p[-1]: continue
    e=M(ix(a,b) for a,b in zip(p,p[1:]))
    paths.add(e)
    one[e&1023].add(e>>10)
    two[e>>14][e&63][(e>>6)&15].add((e>>10)&15)
p4={M(ix(a,b) for a,b in zip(p,p[1:])) for p in I.permutations(range(4))}
roots={146:[16384],161:[16384],170:[16384],175:[0],179:[16384],186:[4],189:[0],
       190:[2048],192:[4],194:[512],195:[2048],197:[0,64],199:[0],200:[512],
       201:[0,1],203:[0,64],204:[8],205:[0,1],206:[0,8,128],207:[0,4,8]}
atlas=nx.graph_atlas_g()
def add(A,t):
    n=len(A)
    return tuple(s+(((t>>i)&1)<<n) for i,s in enumerate(A))+(t,)
def info(i,w):
    g=atlas[i]
    P=sorted(set(g)-set(nx.articulation_points(g)))
    A=tuple(M(g[x]) for x in range(6))
    for j,x in enumerate(P):
        A=add(A,(1<<x)|M(6+h for h in range(j) if w>>ix(h,j)&1))
    L={0}
    # For these remaining maximum masks the previous palette below w
    # consisted only of zero and the indicated single-edge orbits.
    for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        p=[ix(P.index(f[P[x]]),P.index(f[P[y]])) for x,y in pairs(len(P))]
        for a in roots[i]:
            if a<=w: L.add(M(p[h] for h in bits(a)))
    return A,P,L
def parts(A,s):
    while s:
        t=s&-s
        while True:
            u=t|(s&U(A[v] for v in bits(t)))
            if t==u: break
            t=u
        yield t
        s^=t

def node(A,P,L,F):
    n=len(A); full=(1<<n)-1; q=len(P)
    trans=[(Q,code(A,Q)) for Q in I.product(*[
        [v for v in range(6,n) if A[v]&63==1<<a] for a in P])]
    if any(w not in L for Q,w in trans): return "transversal",()
    V=((1<<(1<<n))-1)&~pat(n,(0,1,2,3,4,5),0)
    for Q in I.combinations(range(n),5):
        for p in one.get(code(A,Q),()): V&=~pat(n,Q,p)
    color={1<<v:j for j,v in enumerate(P)}
    rows=[M(ix(j,k) for k in range(q) if j!=k) for j in range(q)]
    T=[]; groups=defaultdict(int)
    for t in bits(V):
        j=color.get(t&63,-1)
        if j>=0:
            s=tuple(M(ix(j,k) for k in range(q) if j!=k and t>>Q[k]&1) for Q,_ in trans)
            if not all((w&~rows[j]|v) in L for (_,w),v in zip(trans,s)): continue
            groups[j,s]|=1<<len(T)
        T.append(t)
    nt=len(T); out=(1<<nt)-1
    inc=[M(j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
    E=[[out]*nt for _ in range(2)]
    for (a,sa),(b,sb) in I.combinations(groups,2):
        if a==b: continue
        z=1<<ix(a,b)
        for e in (0,1):
            if all((w&~(rows[a]|rows[b])|((u|v)&~z)|(z if e else 0)) in L
                   for (_,w),u,v in zip(trans,sa,sb)): continue
            ga,gb=groups[a,sa],groups[b,sb]
            for h in bits(ga): E[e][h]&=~gb
            for h in bits(gb): E[e][h]&=~ga
    p4pins=[]
    for Q in I.combinations(range(n),4):
        k=code(A,Q)
        if k in p4: p4pins.append(M(Q))
        if k not in two[0] and k not in two[1]: continue
        gs=[out]
        for x in Q: gs=[b&~inc[x] for b in gs]+[b&inc[x] for b in gs]
        for e in (0,1):
            for a,bs in two[e].get(k,{}).items():
                drop=U(gs[b] for b in bs)
                if drop:
                    for h in bits(gs[a]): E[e][h]&=~drop
    assert all(r>>h&1 for h,r in enumerate(E[1]))
    ob=[]; rel=[]
    # Also use the universal result of turn 3: a connected noncograph
    # six-set cannot dominate when connected domination number is six.
    # For a mixed six-set it suffices to find a P4 in its five pins.
    for d in (4,5,6):
        for Q in I.combinations(range(n),d):
            s=M(Q)
            noncog=d>=5 and any((x&s)==x for x in p4pins)
            if d==6 and not noncog: continue
            cover=s|U(A[x] for x in Q)
            missing=out&~U(inc[x] for x in Q)
            comps=list(parts(A,s))
            if d>=5 and cover==full and len(comps)==1:
                if not missing: return "dominating",Q
                ob.append((Q,missing))
            if d==4 or d==5 and noncog:
                eligible=out
                for x in bits(full&~cover): eligible&=inc[x]
                for part in comps: eligible &= U(inc[x] for x in bits(part))
                if eligible: rel.append((eligible,missing))
    live=out
    while True:
        new=live
        for Q,s in ob:
            pool=s&live
            if not pool: return "dominating",Q
            for h in bits(new&~pool):
                if not pool&(E[0][h]|E[1][h]): new^=1<<h
        for eligible,missing in rel:
            pool=missing&live
            for h in bits(eligible&new):
                if not pool&E[0][h]: new^=1<<h
        if new==live: break
        live=new
    R=[A[v]|(1<<v)|((inc[v]&live)<<n) for v in range(n)]+[
        t|(((E[1][j]|1<<j)&live)<<n) for j,t in enumerate(T)]
    C=list(I.combinations_with_replacement(range(n),3)); ci={c:j for j,c in enumerate(C)}
    S=[(full|(live<<n))&~(R[a]|R[b]|R[c]) for a,b,c in C]
    step=[list(bits(A[i]|1<<i)) for i in range(n)]
    moves=None; hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in S))
        if not all(S): return "opening",(C[S.index(0)],hist)
        for c,r in F:
            if not S[ci[c]]>>r&1: return "focus",(c,r,hist)
        if moves is None:
            moves=[{ci[tuple(sorted(t))] for t in I.product(step[a],step[b],step[c])} for a,b,c in C]
        pre={s:U(R[h] for h in bits(s)) for s in set(S)}
        B=[pre[s] for s in S]; N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            N.append(s)
        if N==S: break
        S=N
    # Obtain further guaranteed winning pinned states when the robber
    # has just one possible reply, and it is an already pinned vertex.
    forced=set(F); stack=list(F); ops=[]
    while stack:
        c,r=stack.pop()
        for j in sorted(moves[ci[c]]):
            b=S[j]&R[r]
            assert b
            if not b&full: ops.append((b.bit_count(),0,C[j],b))
            elif b.bit_count()==1:
                z=(C[j],b.bit_length()-1)
                if z not in forced: forced.add(z); stack.append(z)
    ops += [(s.bit_count(),1,c,s) for c,s in zip(C,S) if not s&full]
    ops += [((b&live).bit_count(),2,Q,(b&live)<<n) for Q,b in ob]
    if ops:
        k,kind,c,b=min(ops)
        return "branch",(kind,c,tuple(T[h-n] for h in bits(b)),live.bit_count(),len(forced))
    c,s=min(zip(C,S),key=lambda cs:(cs[1].bit_count(),cs[0]))
    return "stuck",(c,list(bits(s&full)),[T[h-n] for h in bits(s&~full)],live.bit_count(),len(forced))

summary=Counter(); outstanding=[]
for i,ws in roots.items():
    for w in ws:
        A,P,L=info(i,w); logs=Counter(); leftovers=[]
        def dfs(A,seq,F):
            if time.monotonic()-start>250:
                leftovers.append((seq,"time")); return
            why,data=node(A,P,L,F)
            if why not in ("branch","stuck"):
                logs[why]+=1; return
            if why=="stuck" or len(seq)>=3 or len(data[2])>12:
                leftovers.append((seq,why,data)); return
            kind,c,ts,nt,fc=data
            logs["branch"]+=1
            for t in ts:
                dfs(add(A,t),seq+(t,),F+(((c,len(A)),) if kind!=2 else ()))
        dfs(A,(),())
        summary.update(logs)
        if leftovers: outstanding.append((i,w,len(leftovers)))
        print("ROOT",i,w,"nodes",dict(logs),"unresolved",len(leftovers),
              "sample",leftovers[:3],flush=True)
print("TOTAL",dict(summary),"OUTSTANDING",outstanding,"seconds",round(time.monotonic()-start,1))
```
