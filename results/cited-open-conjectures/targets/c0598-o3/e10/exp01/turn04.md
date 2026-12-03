```python
import itertools as I, time, networkx as nx
from functools import lru_cache
from collections import defaultdict, Counter

start=time.monotonic()
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def mask(Q): return sum(1<<v for v in Q)
def U(Q):
    a=0
    for v in Q: a|=v
    return a
@lru_cache(None)
def pairs(n): return tuple((x,y) for y in range(n) for x in range(y))
def ix(x,y):
    if x>y: x,y=y,x
    return y*(y-1)//2+x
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
    e=mask(ix(a,b) for a,b in zip(p,p[1:]))
    one[e&1023].add(e>>10)
    two[e>>14][e&63][(e>>6)&15].add((e>>10)&15)
atlas=nx.graph_atlas_g()
def add(A,t):
    n=len(A)
    return tuple(s+(((t>>i)&1)<<n) for i,s in enumerate(A))+(t,)
def root(i,w):
    g=atlas[i]
    P=sorted(set(g)-set(nx.articulation_points(g)))
    A=tuple(mask(g[x]) for x in range(6))
    for j,x in enumerate(P):
        A=add(A,(1<<x)|mask(6+h for h in range(j) if w>>ix(h,j)&1))
    return A
def types(A):
    n=len(A)
    s=((1<<(1<<n))-1)&~pat(n,(0,1,2,3,4,5),0)
    for Q in I.combinations(range(n),5):
        for p in one.get(code(A,Q),()): s &= ~pat(n,Q,p)
    return s
def connected(A,s):
    t=s&-s
    while True:
        u=t|(s&U(A[v] for v in bits(t)))
        if t==u: return t==s
        t=u
def obligations(A,V):
    n=len(A)
    full=(1<<n)-1
    for Q in I.combinations(range(n),5):
        s=mask(Q)
        if (s|U(A[x] for x in Q))==full and connected(A,s):
            yield Q,V&pat(n,Q,0)
def game(A,V,focus=None):
    n=len(A)
    T=list(bits(V))
    full=(1<<(n+len(T)))-1
    out=full^((1<<n)-1)
    inc=[mask(n+j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
    R=[A[i]|(1<<i)|inc[i] for i in range(n)]+[out|t for t in T]
    C=list(I.combinations_with_replacement(range(n),3))
    ci={c:j for j,c in enumerate(C)}
    S=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    def verdict(S):
        if focus is not None and not S[ci[focus]]>>(n-1)&1: return "focus"
        if not all(S): return "opening"
    why=verdict(S)
    if why: return why,None
    for Q in I.combinations(range(n),4):
        rows=two[1].get(code(A,Q))
        if not rows: continue
        grp=[out]
        for x in Q: grp=[b&~inc[x] for b in grp]+[b&inc[x] for b in grp]
        for p,qs in rows.items():
            drop=U(grp[q] for q in qs)
            if drop:
                for h in bits(grp[p]): R[h]&=~drop
    assert all(r>>h&1 for h,r in enumerate(R))
    step=[list(bits(A[i]|1<<i)) for i in range(n)]
    moves=[{ci[tuple(sorted(t))] for t in I.product(step[a],step[b],step[c])} for a,b,c in C]
    while True:
        pre={s:U(R[h] for h in bits(s)) for s in set(S)}
        B=[pre[s] for s in S]
        N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            N.append(s)
        why=verdict(N)
        if why: return why,None
        if S==N: return "open",(C,S,T)
        S=N

roots=[(77,0),(92,0),(111,0),(117,0),(133,0),(135,0),(144,0),(146,0),(146,16384),(156,0),(158,0),(161,0),(161,16384),(165,0),(170,0),(170,16384),(175,0),(177,0),(179,0),(179,16384),(186,0),(186,4),(189,0),(190,0),(190,2048),(191,0),(192,0),(192,4),(194,0),(194,512),(195,0),(195,2048),(197,0),(197,64),(197,193),(199,0),(200,0),(200,512),(201,0),(201,1),(201,7),(203,0),(203,64),(203,193),(204,0),(204,8),(205,0),(205,1),(205,193),(206,0),(206,8),(206,128),(206,193),(206,729),(207,0),(207,4),(207,8),(207,25),(207,63),(207,388),(207,1023),(207,22916),(207,32767)]
def opening(A,C,S,T):
    n=len(A)
    # Condition on an actual robber vertex for a single opening. Avoid
    # already pinned robber vertices; they would give no branching progress.
    rows=[(s.bit_count(),c,s) for c,s in zip(C,S) if s&((1<<n)-1)==0]
    if not rows: return None,[]
    _,c,s=min(rows)
    return c,[T[h-n] for h in bits(s)]

def automorphisms(A,c):
    G=nx.Graph()
    n=len(A)
    for x in range(n):
        G.add_node(x,label=(x<6,c.count(x)))
        G.add_edges_from((x,y) for y in bits(A[x]) if y<x)
    return [tuple(f[x] for x in range(n)) for f in nx.isomorphism.GraphMatcher(
        G,G,node_match=lambda a,b:a["label"]==b["label"]).isomorphisms_iter()]
def reps(A,c,ts):
    perms=automorphisms(A,c)
    rem=set(ts)
    out=[]
    while rem:
        t=min(rem)
        orb={mask(p[x] for x in bits(t)) for p in perms}
        assert orb<=rem
        rem-=orb
        out.append((t,len(orb)))
    return out

todo=[]
for i,w in roots:
    A=root(i,w)
    V=types(A)
    why,data=game(A,V)
    assert why=="open"
    c,ts=opening(A,*data)
    if c is None:
        print("NO ALL-OUTSIDE ROW",i,w)
        continue
    rr=reps(A,c,ts)
    todo.append((len(rr),V.bit_count(),i,w,c,rr))
print("OPENING SIZES (#symmetry branches : #roots)",sorted(Counter(x[0] for x in todo).items()),flush=True)
closed=[]
openroots=[]
tally=Counter()
for _,nt,i,w,c,rr in sorted(todo):
    A=root(i,w)
    local=Counter()
    left=[]
    for t,sz in rr:
        if time.monotonic()-start>252: break
        B=add(A,t)
        V=types(B)
        best=min(obligations(B,V),key=lambda z:z[1].bit_count(),default=(None,None))
        if best[1]==0:
            why="CDS"
        else:
            why,data=game(B,V,c)
        local[why]+=1
        if why=="open":
            left.append((t,sz,V.bit_count(),None if best[1] is None else best[1].bit_count()))
    tally.update(local)
    if sum(local.values())!=len(rr):
        print("PARTIAL",i,w,c,dict(local),"of",len(rr),"left",left,flush=True)
        break
    if not left: closed.append((i,w))
    else: openroots.append((i,w))
    print("ROOT",i,w,"opening",c,"raw/reps",sum(sz for t,sz in rr),len(rr),
          "outcomes",dict(local),"surviving (trace,orbit,types,minOb)",left,flush=True)
print("CLOSED",closed,"RESIDUAL",openroots,"CHILDREN",dict(tally),"SECONDS",round(time.monotonic()-start,1))
```
