```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

# Audit the order-five dependency, including the two disputed terminal
# domination claims. The only assumed smaller result in the search is
# capture with a dominating biclique of order at most four.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def bm(it): return sum(1<<i for i in it)
def add(g,m): return tuple(s|(((m>>i)&1)<<len(g)) for i,s in enumerate(g))+(m,)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def mat(n,m):
    g=[0]*n
    for t,(i,j) in enumerate(C(range(n),2)):
        if m>>t&1: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def comps(g,S):
    rem=bm(S); cs=[]
    while rem:
        q=rem&-rem
        while True:
            z=q
            for i in bits(q): z|=rem&~g[i]
            if z==q: break
            q=z
        cs.append(q); rem^=q
    return cs
def p6(g):
    def go(p,av):
        if len(p)==6: return p
        u=p[-1]; rest=av&~(g[u]|1<<u)
        for v in bits(g[u]&av):
            h=go(p+(v,),rest)
            if h: return h
    return next((h for i in range(len(g)) if (h:=go((i,),((1<<len(g))-1)^(1<<i)))),None)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
Q=tuple(range(5)); E=list(C(range(6),2))
def slots(es): return tuple(E.index(t) for t in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    one[proj(e,slots(C(Q,2)))].add(proj(e,slots((i,5) for i in Q)))
    k=proj(e,slots(C(range(4),2)))
    u,v=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][k][u].add(v)
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=8000)
def cube(n,S,h):
    z=(1<<(1<<n))-1
    for i,s in enumerate(S): z &= coord(n,s) if h>>i&1 else ~coord(n,s)
    return z
def candidates(g,P=None):
    n=len(g)
    if P is None: allowed=((1<<(1<<n))-1)&~cube(n,Q,0)
    else:
        z=bm(P); allowed=z|(z<<(1<<(n-1)))
    for S in C(range(n),5):
        if P is not None and n-1 not in S: continue
        for h in one.get(pat(g,S),()): allowed &= ~cube(n,S,h)
    return list(bits(allowed))

# Choose Q globally minimizing (unbalanced, edge count, canonical mask).
# A sparser or preferred alternate dominating five-set can then be rejected
# without assuming any five-vertex case already proved.
rank={}
for m in range(1024):
    g=mat(5,m); cs=comps(g,Q)
    if len(cs)==1: continue
    balanced=any(all(g[i]&~bm(L)&31==31^bm(L) for i in L) for L in C(Q,2))
    canon=min(pat(g,p) for p in permutations(Q))
    rank[m]=(not balanced,m.bit_count(),canon)
def seed(q,I,w):
    g=mat(5,q); W=mat(len(I),w)
    for j,i in enumerate(I): g=add(g,(1<<i)|((W[j]&((1<<j)-1))<<5))
    return g

for w in (0,1):
    for m,S in [(899,(0,1,2,3,10)),(995,(0,2,7,10))]:
        g=add(seed(1023,Q,w),m)
        if p6(g):
            print("terminal",w,m,"already induces",p6(g)); continue
        cl=[s|1<<i for i,s in enumerate(g)]
        holes=((1<<len(g))-1)
        for i in S: holes&=~cl[i]
        ms=[v for v in candidates(g) if not v&bm(S)]
        for v in ms: assert not p6(add(g,v))
        def single_ok(v):
            q=v&31
            if q.bit_count()!=1: return True
            i=q.bit_length()-1
            W=list(range(5,10)); W[i]=len(g)
            h=pat(add(g,v),W)
            return (h.bit_count(),-h)<=(w.bit_count(),-w)
        mx=[v for v in ms if single_ok(v)]
        print("terminal",w,m,"S",S,"complement component sizes",
              [s.bit_count() for s in comps(g,S)],"named holes",list(bits(holes)),
              "P6-compatible unnamed holes",len(ms),"after maximality",len(mx),
              "first masks",mx[:6],flush=True)

def inspect(g,I,w,rk,P,marks):
    n=len(g); low=(1<<n)-1
    def color(m):
        q=m&31
        return q.bit_length()-1 if q.bit_count()==1 else -1
    cs=[[j for j in range(5,n) if color(g[j])==i] for i in I]
    def better(h,classes):
        for vs in product(*classes):
            z=pat(h,vs)
            if (z.bit_count(),-z)>(w.bit_count(),-w): return True
        return False
    if better(g,cs): return "better private witnesses",None
    M=[]
    for m in candidates(g,P):
        k=color(m)
        if k in I:
            test=cs.copy(); test[I.index(k)]=[n]
            if better(add(g,m),test): continue
        M.append(m)
    L=len(M); F=(1<<L)-1
    cl=[s|1<<i for i,s in enumerate(g)]
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    rel=[[F]*L for _ in range(2)]
    def groups(S):
        g0=[F]
        for s in S: g0=[z&~see[s] for z in g0]+[z&see[s] for z in g0]
        return g0
    for S in C(range(n),4):
        typ=pat(g,S)
        if all(typ not in h for h in two): continue
        gr=groups(S)
        for e in (0,1):
            for h,ks in two[e].get(typ,{}).items():
                z=0
                for k in ks: z|=gr[k]
                if z:
                    for j in bits(gr[h]): rel[e][j]&=~z
    private=defaultdict(list); needed=bm(sum(cs,[]))
    for j,m in enumerate(M):
        k=color(m)
        if k in I: private[I.index(k),m&needed].append(j)
    pg=[(i,m,js,bm(js)) for (i,m),js in private.items()]
    for a,(i,m,js,J) in enumerate(pg):
        for k,v,ks,K in pg[:a]:
            if i==k: continue
            test=cs.copy(); test[i]=[n]; test[k]=[n+1]
            for e in (0,1):
                if any(rel[e][j]&K for j in js) and better(add(add(g,m),v|(e<<n)),test):
                    for j in js: rel[e][j]&=~K
                    for j in ks: rel[e][j]&=~J
    comp=[a|b|1<<j for j,(a,b) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
         m|((y|1<<j)<<n) for j,(m,y) in enumerate(zip(M,rel[1]))]
    def cover(rows,src,tgt):
        z=0
        for j in bits(src):
            z|=rows[j]
            if z&tgt==tgt: break
        return z
    def contains(v):
        z=F
        for j in bits(v): z&=see[j]
        return z
    must={}; cond=set()
    for k in range(2,6):
        for S in C(range(n),k):
            a=low; v=F
            for i in S: a&=~cl[i]; v&=~see[i]
            if k==3 or (k==4 and len(comps(g,S))>1) or (k==5 and rank.get(pat(g,S),(2,))<rk):
                if not a: must[v]=None
            if k==5: continue
            ap=contains(a)
            if not ap: continue
            if k>=3:
                shape=mat(k,pat(g,S)); good=0
                for h,f in enumerate(groups(S)):
                    if not f: continue
                    H=add(shape,h)
                    if k==3: yes=len(comps(H,(0,1,2,3)))>1
                    else: yes=rank.get(pat(H,Q),(2,))<rk
                    if yes: good|=f
                ap &= good
            if ap: cond.add((ap,v))
    Cs=list(CR(range(n),3)); ix={c:i for i,c in enumerate(Cs)}
    moves=[{ix[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=F
    while True:
        old=pool
        for v in must:
            src=v&pool; tgt=pool&~v
            if not src: return "coexistence",None
            if tgt: pool &= ~tgt|cover(comp,src,tgt)
        for ap,v in cond:
            tgt=ap&pool
            if tgt: pool &= ~tgt|cover(rel[0],pool&v,tgt)
        if old!=pool: continue
        full=low|(pool<<n)
        T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            if any(not T[ix[c]]>>r&1 for c,r in marks): return "marked",None
            H={t:cover(adj,t,full) for t in set(T)}
            U=[]
            for v,ds in zip(T,moves):
                for j in ds:
                    v &= H[T[j]]
                    if not v: break
                U.append(v)
            if T==U: break
            T=U
        if not all(T): return "opening",None
        oldn=len(must)
        for c,s in zip(Cs,T):
            if not s&low: must[s>>n]=c
        for c,r in marks:
            for j in moves[ix[c]]:
                s=adj[r]&T[j]
                if not s: return "reply",None
                if not s&low: must[s>>n]=Cs[j]
        if oldn==len(must): break
    opts=[((v&pool).bit_count(),c is None,v&pool,c) for v,c in must.items()]
    if not opts: return "no forced new vertex",None
    _,_,v,c=min(opts,key=lambda x:x[:3])
    return "split",([M[j] for j in bits(v)],c,[M[j] for j in bits(pool)])

start=monotonic()
count=Counter(); front=[]
for rk in sorted(set(rank.values())):
    q=rk[2]; G=mat(5,q)
    I=tuple(i for i in Q if len(comps(G,tuple(j for j in Q if i!=j)))>1)
    # If deleting i preserves a spanning biclique but i has no exterior
    # private witness, the smaller biclique dominates, by the prerequisite.
    aut=[tuple(I.index(p[i]) for i in I) for p in permutations(Q) if pat(G,p)==q]
    seeds=[]
    for w in range(1<<(len(I)*(len(I)-1)//2)):
        W=mat(len(I),w)
        if min(pat(W,p) for p in aut)!=w: continue
        if not p6(seed(q,I,w)): seeds.append(w)
    hist=Counter(); misses=[]
    for w in seeds:
        t0=monotonic(); states=[0]; stopped=[]
        def visit(g,P,marks,trail):
            if len(g)>15 or states[0]>=100 or monotonic()-t0>5 or monotonic()-start>252:
                stopped.append((trail,"limit")); return
            states[0]+=1
            st,data=inspect(g,I,w,rk,P,marks); hist[st]+=1
            if st=="no forced new vertex": stopped.append((trail,st))
            if data:
                ms,c,pool=data
                for m in ms:
                    f=add(g,m)
                    assert not p6(f)
                    visit(f,pool,marks+((c,len(g)),) if c is not None else marks,trail+(m,))
        visit(seed(q,I,w),None,(),())
        if stopped: misses.append((w,len(stopped),stopped[0]))
    label="1+4 only" if rk[0] else "2+3"
    print(label,"Q",q,"private colors",I,"seeds",len(seeds),"nodes",dict(hist),
          "incomplete",misses[:8],"number incomplete",len(misses),flush=True)
    count[label,"seeds"]+=len(seeds); count[label,"closed"]+=len(seeds)-len(misses)
    front.extend((q,w) for w,_,_ in misses)
print("conditional audit totals",dict(count),"incomplete seed IDs",front,
      "seconds",round(monotonic()-start,1))
```
