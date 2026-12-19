```python
import itertools as it, networkx as nx, time
from functools import lru_cache
from collections import Counter, defaultdict

start=time.monotonic()
def ids(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def M(vs): return sum(1<<v for v in vs)
def U(xs):
    a=0
    for x in xs: a|=x
    return a
def edge(i,j):
    if i>j: i,j=j,i
    return j*(j-1)//2+i
@lru_cache(None)
def pairs(n): return tuple((i,j) for j in range(n) for i in range(j))
def enc(A,Q):
    return sum(((A[Q[i]]>>Q[j])&1)<<b for b,(i,j) in enumerate(pairs(len(Q))))
def add(A,t):
    n=len(A)
    return tuple(s|(((t>>i)&1)<<n) for i,s in enumerate(A))+(t,)

# Generate obstructions by a different test: connectedness, degree sequence
# and edge count, not the vertex orders of paths.
def components(A,s):
    while s:
        a=s&-s
        while True:
            b=a|(U(A[i] for i in ids(a))&s)
            if b==a: break
            a=b
        yield a
        s^=a
B1=defaultdict(set)
B2=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
paths=set()
for es in it.combinations(pairs(6),5):
    H=[0]*6
    for a,b in es: H[a]|=1<<b; H[b]|=1<<a
    if sorted(x.bit_count() for x in H)!=[1,1,2,2,2,2] or next(components(H,63))!=63: continue
    e=enc(H,range(6)); paths.add(e)
    B1[e&1023].add(e>>10)
    B2[e>>14][e&63][(e>>6)&15].add((e>>10)&15)
assert len(paths)==360
@lru_cache(None)
def col(n,j):
    k=1<<j
    return int.from_bytes(b'\x00','little') | (((1<<(1<<n))-1)//((1<<k)+1)<<k)
@lru_cache(12000)
def pattern(n,Q,p):
    z=(1<<(1<<n))-1
    for j,x in enumerate(Q): z &= col(n,x) if p>>j&1 else ~col(n,x)
    return z
def allowed(A):
    n=len(A)
    z=((1<<(1<<n))-1)&~pattern(n,tuple(range(6)),0)
    for Q in it.combinations(range(n),5):
        for p in B1.get(enc(A,Q),()): z &= ~pattern(n,Q,p)
    return z
def small(A,V):
    n=len(A); full=(1<<n)-1
    for Q in it.combinations(range(n),5):
        s=M(Q)
        if s|U(A[x] for x in Q)==full and next(components(A,s))==s and not V&pattern(n,Q,0):
            return Q

# Enumerate by adding one private at a time; no forced witness edges are
# assumed. A canonical mask is the minimum over automorphisms of D.
atlas=nx.graph_atlas_g()
root={}; raw={}; Pmap={}; cert=[]
count=Counter()
for i,g in enumerate(atlas):
    if len(g)!=6 or not nx.is_connected(g) or g.number_of_edges()==15: continue
    count["cores"]+=1
    D=tuple(M(g[x]) for x in range(6))
    p4=any(sorted((D[x]&M(Q)).bit_count() for x in Q)==[1,1,2,2] for Q in it.combinations(range(6),4))
    P=tuple(sorted(set(g)-set(nx.articulation_points(g)))); Pmap[i]=P
    perms=[tuple(edge(P.index(f[P[x]]),P.index(f[P[y]])) for x,y in pairs(len(P)))
           for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    def grow(A,j):
        if j==len(P):
            w=enc(A,range(6,len(A)))
            count["labeled"]+=1
            if (i,w) in raw: return
            orb={M(p[b] for b in ids(w)) for p in perms}
            a=min(orb)
            for x in orb: raw[i,x]=a
            if a!=w:
                H=D
                for k,v in enumerate(P):
                    H=add(H,(1<<v)|M(6+b for b in range(k) if a>>edge(k,b)&1))
            else: H=A
            count["orbits"]+=1
            q=small(H,allowed(H))
            if q is not None:
                count["pure5"]+=1
                if p4: cert.append((i,a,list(g.edges()),P,q))
            else:
                assert not p4
                root[i,a]=H
            return
        z=allowed(A)&pattern(len(A),tuple(range(6)),1<<P[j])
        for t in ids(z): grow(add(A,t),j+1)
    if enc(D,range(6)) not in paths: grow(D,0)
print("INDEPENDENT ROOT ENUMERATION",dict(count),"noncograph forced five-sets",cert,flush=True)
assert (count["cores"],count["labeled"],count["orbits"],count["pure5"])==(111,396,184,119)

def model(A,P,L):
    n=len(A); full=(1<<n)-1
    V=allowed(A)
    T=[]; groups=defaultdict(int)
    if L is not None:
        q=len(P)
        trans=[(Q,enc(A,Q)) for Q in it.product(*[
            [x for x in range(6,n) if A[x]&63==1<<a] for a in P])]
        if any(w not in L for Q,w in trans): return "transversal",()
        rows=[M(edge(j,k) for k in range(q) if j!=k) for j in range(q)]
    for t in ids(V):
        if L is not None and (t&63).bit_count()==1 and (t&63).bit_length()-1 in P:
            j=P.index((t&63).bit_length()-1)
            s=tuple(M(edge(j,k) for k in range(q) if j!=k and t>>Q[k]&1) for Q,_ in trans)
            if any((w&~rows[j]|v) not in L for (_,w),v in zip(trans,s)): continue
            groups[j,s]|=1<<len(T)
        T.append(t)
    out=(1<<len(T))-1
    inc=[M(h for h,t in enumerate(T) if t>>i&1) for i in range(n)]
    E=[[out]*len(T) for e in range(2)]
    for (a,sa),(b,sb) in it.combinations(groups,2):
        if a==b: continue
        bit=1<<edge(a,b)
        ga,gb=groups[a,sa],groups[b,sb]
        for e in (0,1):
            if all((w&~(rows[a]|rows[b])|((x|y)&~bit)|e*bit) in L
                   for (_,w),x,y in zip(trans,sa,sb)): continue
            for h in ids(ga): E[e][h]&=~gb
            for h in ids(gb): E[e][h]&=~ga
    for Q in it.combinations(range(n),4):
        k=enc(A,Q)
        if all(k not in B2[e] for e in (0,1)): continue
        gs=[out]
        for v in Q: gs=[s&~inc[v] for s in gs]+[s&inc[v] for s in gs]
        for e in (0,1):
            for x,ys in B2[e].get(k,{}).items():
                block=U(gs[y] for y in ys)
                if block:
                    for h in ids(gs[x]): E[e][h]&=~block

    # Only use gamma_c >= 6 here, never a result about another six-core.
    pure=[]; mixed=[]
    for d in (4,5):
        for Q in it.combinations(range(n),d):
            s=M(Q); miss=full&~(s|U(A[x] for x in Q))
            b=out&~U(inc[x] for x in Q)
            if d==5:
                if not miss and next(components(A,s))==s: pure.append(b)
            else:
                a=out
                for x in ids(miss): a&=inc[x]
                for part in components(A,s): a&=U(inc[x] for x in ids(part))
                if a: mixed.append((a,b))
    live=out
    while True:
        z=live
        for b in pure:
            b &= live
            if not b: return "pure5",()
            for h in ids(live&~b):
                if not (E[0][h]|E[1][h])&b: z&=~(1<<h)
        for a,b in mixed:
            for h in ids(z&a):
                if not E[0][h]&b&live: z&=~(1<<h)
        if z==live: break
        live=z
    R=[A[v]|(1<<v)|((inc[v]&live)<<n) for v in range(n)]+[
        t|(((E[1][h]|1<<h)&live)<<n) for h,t in enumerate(T)]
    C=list(it.combinations_with_replacement(range(n),3)); idx={c:j for j,c in enumerate(C)}
    step=[tuple(ids(A[v]|(1<<v))) for v in range(n)]
    moves=[{idx[tuple(sorted(t))] for t in it.product(*(step[v] for v in c))} for c in C]
    S=[(full|(live<<n))&~U(R[v] for v in c) for c in C]
    return "ready",(C,idx,moves,R,S,T,live,pure)

def solve(A,P,L,F):
    why,data=model(A,P,L)
    if why!="ready": return why,()
    C,idx,moves,R,S,T,live,pure=data; n=len(A); pins=(1<<n)-1
    hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in S))
        if not all(S): return "opening",(C[S.index(0)],hist)
        for c,r in F:
            if not S[idx[c]]>>r&1: return "focus",(c,r,hist)
        pre={s:U(R[h] for h in ids(s)) for s in set(S)}
        back=[pre[s] for s in S]; N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= back[j]
                if not s: break
            N.append(s)
        if N==S: break
        S=N
    opts=[]
    def option(kind,locations):
        ls=tuple(locations)
        if all(h>=n for j,h in ls):
            opts.append((len(ls),kind,ls))
    for j,s in enumerate(S):
        if not s&pins: option(1,((j,h) for h in ids(s)))
    for b in pure: option(2,((-1,n+h) for h in ids(b&live)))
    for c,r in F:
        for j in moves[idx[c]]:
            t=S[j]&R[r]
            if not t&pins: option(0,((j,h) for h in ids(t)))
    if L=={0} and len(P)==6:
        for c in it.combinations(range(6),3):
            d=tuple(sorted(set(range(6))-set(c)))
            if d<c or idx[d] not in moves[idx[c]]: continue
            def exceptional():
                for j in (idx[c],idx[d]):
                    for h in ids(S[j]):
                        if h<6 or ((A[h] if h<n else T[h-n])&63).bit_count()!=1:
                            yield j,h
            option(3,exceptional())
    if not opts: return "unresolved",()
    k,kind,ls=min(opts)
    if not k: return "no_reply",()
    return "branch",(kind,[(None if j==-1 else C[j],T[h-n]) for j,h in ls],hist)

# A bounded search is used only as a certificate producer: exceeded limits
# return "unresolved", never a win. Stage I has no transversal assumptions.
def tree(A,P,L,F,seq,depth,fan,stat,examples):
    why,data=solve(A,P,L,F)
    if why=="branch":
        kind,ways,hist=data
        if not depth or len(ways)>fan:
            stat["unresolved"]+=1; return False
        stat["branch"]+=1
        for c,t in ways:
            if not tree(add(A,t),P,L,F+(((c,len(A)),) if c is not None else ()),
                        seq+(t,),depth-1,fan,stat,examples): return False
        return True
    stat[why]+=1
    if why!="unresolved" and seq: examples.setdefault(why,(seq,data))
    return why!="unresolved"

pending=[]; total=Counter()
for (i,w),A in root.items():
    st=Counter()
    # Do not branch on large sets: a looser palette is safe in Stage II.
    ok=tree(A,Pmap[i],None,(),(),1,4,st,{})
    total.update(st)
    if not ok: pending.append((i,w))
print("STAGE I",len(root)-len(pending),"global closures;",len(pending),"pending;",dict(total),flush=True)
pending=set(pending)
res=[]; total=Counter(); ex={}
for i,w in sorted(pending):
    L={x for (j,x),a in raw.items() if j==i and a<=w and (i,a) in pending}
    st=Counter()
    ok=tree(root[i,w],Pmap[i],L,(),(),3,16,st,ex)
    if not ok: res.append((i,w))
    total.update(st)
    if i==207: print("K6-e",w,"palette size",len(L),"closed",ok,dict(st),flush=True)
print("STAGE II",len(pending)-len(res),"of",len(pending),"closed;",dict(total))
print("UNRESOLVED",res,"TERMINAL EXAMPLES",ex,"seconds",round(time.monotonic()-start,1))
```
