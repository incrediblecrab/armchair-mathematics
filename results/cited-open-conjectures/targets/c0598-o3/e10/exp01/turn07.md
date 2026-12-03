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
g=nx.graph_atlas_g()[207]
assert len(g)==6 and g.number_of_edges()==14
def add(A,t):
    n=len(A)
    return tuple(s+(((t>>i)&1)<<n) for i,s in enumerate(A))+(t,)
A0=tuple(M(g[x]) for x in range(6))
for x in range(6): A0=add(A0,1<<x)
print("D nonedge",[(x,y) for x,y in pairs(6) if not g.has_edge(x,y)],flush=True)
def parts(A,s):
    while s:
        t=s&-s
        while True:
            u=t|(s&U(A[v] for v in bits(t)))
            if t==u: break
            t=u
        yield t
        s^=t
def prepare(A):
    n=len(A); full=(1<<n)-1
    V=((1<<(1<<n))-1)&~pat(n,(0,1,2,3,4,5),0)
    for Q in I.combinations(range(n),5):
        for p in one.get(code(A,Q),()): V&=~pat(n,Q,p)
    # Maximum transversal zero: different singleton colors are anticomplete.
    singleton=[A[x]&63 for x in range(6,n)]
    T=[t for t in bits(V) if (t&63).bit_count()!=1 or all(
        z==t&63 or z.bit_count()!=1 or not t>>(j+6)&1 for j,z in enumerate(singleton))]
    nt=len(T); out=(1<<nt)-1
    inc=[M(j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
    E=[[out]*nt for _ in range(2)]
    colors=[M(j for j,t in enumerate(T) if t&63==1<<i) for i in range(6)]
    for i,grp in enumerate(colors):
        block=U(colors)^grp
        for h in bits(grp): E[1][h]&=~block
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
    ob=[]; rel=[]
    # Only K6 and K6-e are still allowed as dominating six-sets.
    for d in (4,5,6):
        for Q in I.combinations(range(n),d):
            s=M(Q)
            edges=sum((A[x]&s).bit_count() for x in Q)//2
            if d==6 and edges>=14: continue
            cover=s|U(A[x] for x in Q)
            missing=out&~U(inc[x] for x in Q)
            comps=list(parts(A,s))
            if d>=5 and cover==full and len(comps)==1:
                if not missing: return "dominating",Q
                ob.append((Q,missing))
            if d<=5:
                eligible=out
                for x in bits(full&~cover): eligible&=inc[x]
                for part in comps: eligible &= U(inc[x] for x in bits(part))
                if d==5 and edges>=9 and eligible:
                    eligible=M(h for h in bits(eligible) if edges+(T[h]&s).bit_count()<14)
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
    moves=[tuple(sorted({ci[tuple(sorted(t))] for t in I.product(step[a],step[b],step[c])})) for a,b,c in C]
    return "ready",(T,live,R,C,ci,S,moves,ob)
def play(R,S,moves,F):
    hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in S))
        if not all(S): return "opening",S.index(0),hist,S
        for j,r in F:
            if not S[j]>>r&1: return "focus",(j,r),hist,S
        pre={s:U(R[h] for h in bits(s)) for s in set(S)}
        B=[pre[s] for s in S]; N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            N.append(s)
        if N==S: return "open",None,hist,S
        S=N
def node(A,F):
    why,data=prepare(A)
    if why!="ready": return why,data
    T,live,R,C,ci,S,moves,ob=data
    n=len(A); full=(1<<n)-1
    F={(ci[c],r) for c,r in F}
    why,at,hist,S=play(R,S,moves,F)
    if why!="open": return why,(C[at] if why=="opening" else (C[at[0]],at[1]),hist)
    # Each all-D complementary triple pair admits a joint switch in both
    # directions. Evasion necessitates a nonprivate robber state on at
    # least one side: consecutive singleton colors on opposite sides differ.
    opts=[]
    for c in I.combinations(range(6),3):
        d=tuple(sorted(set(range(6))-set(c)))
        if c>=d: continue
        j,k=ci[c],ci[d]
        assert k in moves[j] and j in moves[k]
        ways=[]
        for row in (j,k):
            for h in bits(S[row]):
                if h<n:
                    assert h>=6
                    t=A[h]
                else: t=T[h-n]
                if (t&63).bit_count()>=2: ways.append((row,h))
        if not ways: return "complement",c
        if all(h>=n for _,h in ways): opts.append((len(ways),0,tuple(ways)))
    for Q,b in ob:
        ways=tuple((-1,n+h) for h in bits(b&live))
        opts.append((len(ways),1,ways))
    forced=set(F); stack=list(F)
    while stack:
        j,r=stack.pop()
        for k in moves[j]:
            b=S[k]&R[r]
            if not b&full: opts.append((b.bit_count(),2,tuple((k,h) for h in bits(b))))
            elif b.bit_count()==1:
                v=(k,b.bit_length()-1)
                if v not in forced: forced.add(v); stack.append(v)
    for j,s in enumerate(S):
        if not s&full: opts.append((s.bit_count(),3,tuple((j,h) for h in bits(s))))
    if opts:
        _,kind,ways=min(opts)
    else:
        return "stuck",(len(T),live.bit_count(),len(forced),hist)
    return "branch",(kind,[(None if j==-1 else C[j],T[h-n]) for j,h in ways],hist)

tally=Counter(); leftover=[]; examples={}
def dfs(A,F,seq):
    if time.monotonic()-start>249:
        leftover.append((seq,"time")); return
    why,data=node(A,F)
    if why=="branch":
        kind,ways,h=data
        if len(seq)>=4 or len(ways)>32:
            leftover.append((seq,why,kind,len(ways),ways[:4])); return
        tally["branch"]+=1
        if len(seq)<=1: print("BRANCH",seq,"kind",kind,"children",ways,"states",h,flush=True)
        for c,t in ways:
            dfs(add(A,t),F+(((c,len(A)),) if c is not None else ()),seq+((c,t),))
    elif why=="stuck": leftover.append((seq,why,data))
    else:
        tally[why]+=1; examples.setdefault(why,(seq,data))
dfs(A0,(),())
print("TERMINALS",dict(tally),"unresolved",len(leftover),"examples",examples)
print("RESIDUAL",leftover[:30],"seconds",round(time.monotonic()-start,1))
```
