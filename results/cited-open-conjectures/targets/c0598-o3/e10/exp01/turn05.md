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
def M(q): return sum(1<<x for x in q)
def U(q):
    z=0
    for x in q: z|=x
    return z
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
for p in I.permutations(range(6)):
    if p[0]>p[-1]: continue
    e=M(ix(a,b) for a,b in zip(p,p[1:]))
    one[e&1023].add(e>>10)
    two[e>>14][e&63][(e>>6)&15].add((e>>10)&15)
atlas=nx.graph_atlas_g()
roots={77:[0],92:[0],111:[0],117:[0],133:[0],135:[0],144:[0],146:[0,16384],156:[0],158:[0],161:[0,16384],165:[0],170:[0,16384],175:[0],177:[0],179:[0,16384],186:[0,4],189:[0],190:[0,2048],191:[0],192:[0,4],194:[0,512],195:[0,2048],197:[0,64],199:[0],200:[0,512],201:[0,1,7],203:[0,64],204:[0,8],205:[0,1,193],206:[0,8,128,729],207:[0,4,8,63,32767]}
def add(A,t):
    n=len(A)
    return tuple(s+(((t>>i)&1)<<n) for i,s in enumerate(A))+(t,)
def info(i,w):
    g=atlas[i]
    P=sorted(set(g)-set(nx.articulation_points(g)))
    A=tuple(M(g[x]) for x in range(6))
    for j,x in enumerate(P):
        A=add(A,(1<<x)|M(6+h for h in range(j) if w>>ix(h,j)&1))
    # Choose the largest canonical private graph realized by any transversal.
    # All previous universal eliminations remain valid for every transversal.
    L=set()
    for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        p=[ix(P.index(f[P[x]]),P.index(f[P[y]])) for x,y in pairs(len(P))]
        for a in roots[i]:
            if a<=w: L.add(M(p[h] for h in bits(a)))
    return A,P,L
def connected(A,s):
    t=s&-s
    while True:
        u=t|(s&U(A[v] for v in bits(t)))
        if t==u: return t==s
        t=u
def run(A,P,L,focus=None):
    n=len(A); full=(1<<n)-1; q=len(P)
    choices=[[v for v in range(6,n) if A[v]&63==1<<a] for a in P]
    trans=[(Q,code(A,Q)) for Q in I.product(*choices)]
    if not all(w in L for Q,w in trans): return "transversal",()
    V=((1<<(1<<n))-1)&~pat(n,(0,1,2,3,4,5),0)
    for Q in I.combinations(range(n),5):
        for p in one.get(code(A,Q),()): V&=~pat(n,Q,p)
    color={1<<v:j for j,v in enumerate(P)}
    rows=[M(ix(j,k) for k in range(q) if j!=k) for j in range(q)]
    def changed(t,j,Q):
        return M(ix(j,k) for k in range(q) if j!=k and t>>Q[k]&1)
    def signature(t):
        j=color.get(t&63,-1)
        if j<0: return (-1,())
        return j,tuple(changed(t,j,Q) for Q,_ in trans)
    T=[]; sigs=[]
    for t in bits(V):
        j,s=signature(t)
        if j<0 or all((w&~rows[j]|v) in L for (_,w),v in zip(trans,s)):
            T.append(t); sigs.append((j,s))
    nt=len(T); out=(1<<nt)-1
    inc=[M(j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
    E=[[out]*nt for _ in range(2)]
    # E[0] and E[1] allow, respectively, a nonedge and an edge between
    # distinct outside vertices. They need not be complements.
    groups=defaultdict(int)
    for h,s in enumerate(sigs):
        if s[0]>=0: groups[s]|=1<<h
    for (a,sa),(b,sb) in I.combinations(groups,2):
        if a==b: continue
        z=1<<ix(a,b)
        for e in (0,1):
            if all((w&~(rows[a]|rows[b])|((u|v)&~z)|(z if e else 0)) in L
                   for (_,w),u,v in zip(trans,sa,sb)): continue
            ga,gb=groups[a,sa],groups[b,sb]
            for h in bits(ga): E[e][h]&=~gb
            for h in bits(gb): E[e][h]&=~ga
    for Q in I.combinations(range(n),4):
        k=code(A,Q)
        if k not in two[0] and k not in two[1]: continue
        gs=[out]
        for x in Q: gs=[b&~inc[x] for b in gs]+[b&inc[x] for b in gs]
        for e in (0,1):
            for a,bs in two[e].get(k,{}).items():
                drop=U(gs[b] for b in bs)
                if drop:
                    for h in bits(gs[a]): E[e][h]&=~drop
    assert all(r>>h&1 for h,r in enumerate(E[1]))
    # Necessary witnesses for connected five-sets: five pins, or four
    # pins and the hypothesized vertex t. Permit arbitrarily many twins.
    ob5=[]; ob4=[]
    for d,obs in ((5,ob5),(4,ob4)):
        for Q in I.combinations(range(n),d):
            s=M(Q)
            cover=s|U(A[x] for x in Q)
            missing=out&~U(inc[x] for x in Q)
            if d==5:
                if cover==full and connected(A,s): obs.append((Q,missing))
            else:
                eligible=out
                for x in bits(full&~cover): eligible&=inc[x]
                rem=s
                while rem and eligible:
                    part=rem&-rem
                    while True:
                        u=part|(rem&U(A[x] for x in bits(part)))
                        if u==part: break
                        part=u
                    eligible&=U(inc[x] for x in bits(part))
                    rem^=part
                if eligible: obs.append((eligible,missing))
    live=out
    while True:
        new=live
        for Q,s in ob5:
            pool=s&live
            if not pool: return "CDS",Q
            for h in bits(new&~pool):
                if not pool&(E[0][h]|E[1][h]): new^=1<<h
        for eligible,missing in ob4:
            pool=missing&live
            for h in bits(eligible&new):
                if not pool&E[0][h]: new^=1<<h
        if new==live: break
        live=new
    R=[A[v]|(1<<v)|((inc[v]&live)<<n) for v in range(n)]+[
        t|(((E[1][j]|(1<<j))&live)<<n) for j,t in enumerate(T)]
    C=list(I.combinations_with_replacement(range(n),3))
    ci={c:j for j,c in enumerate(C)}
    S=[(full|(live<<n))&~(R[a]|R[b]|R[c]) for a,b,c in C]
    def verdict(S):
        if focus is not None and not S[ci[focus]]>>(n-1)&1: return "focus"
        if not all(S): return "opening"
    why=verdict(S)
    if why: return why,(nt,live.bit_count())
    step=[list(bits(A[i]|1<<i)) for i in range(n)]
    moves=[{ci[tuple(sorted(t))] for t in I.product(step[a],step[b],step[c])} for a,b,c in C]
    while True:
        pre={s:U(R[h] for h in bits(s)) for s in set(S)}
        B=[pre[s] for s in S]; N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            N.append(s)
        why=verdict(N)
        if why: return why,(nt,live.bit_count())
        if S==N: break
        S=N
    # A branch on any required pool is exhaustive: every extension must
    # realize some member. Otherwise record how many pinned robber starts
    # remain in the best opening for the next stage.
    obligation=min(((s&live).bit_count(),Q,list(bits(s&live))) for Q,s in ob5) if ob5 else None
    d,np,c,row=min((s.bit_count(),(s&full).bit_count(),c,s) for c,s in zip(C,S))
    return "open",(nt,live.bit_count(),d,np,c,
                   None if obligation is None else (obligation[1],[T[h] for h in obligation[2]]))
tally=Counter(); residual=[]
for i,ws in roots.items():
    for w in ws:
        A,P,L=info(i,w)
        why,data=run(A,P,L)
        tally[why]+=1
        if why=="open":
            residual.append((i,w))
            print("OPEN",i,w,"types/live/min row/pinned/opening/obligation",data,flush=True)
        else: print("CLOSED",i,w,why,data,flush=True)
print("RESULT",dict(tally),"residual",residual,"seconds",round(time.monotonic()-start,1))
```
