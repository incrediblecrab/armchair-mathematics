```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,m):
    return tuple(x|(((m>>i)&1)<<len(A)) for i,x in enumerate(A))+(m,)

def paths(A):
    def go(v,rem,p):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        tail=rem&~(A[v]|1<<v)
        for w in bits(A[v]&rem): yield from go(w,tail,p+(w,))
    for v in range(len(A)): yield from go(v,((1<<len(A))-1)^(1<<v),(v,))

def parked(A,r):
    full=(1<<r)-1; N=[m|1<<i for i,m in enumerate(A)]
    S=[full&~m for m in N]
    while all(S):
        I=[]
        for s in S:
            w=0
            for i in bits(s): w|=N[i]&full
            I.append(w)
        T=S[:]
        for j,m in enumerate(N):
            for i in bits(m): T[j]&=I[i]
        if T==S: return True
        S=T
    return False

# At order 24 and maximum degree 9, mark v of degree 9, then a
# maximum-internal-degree h in the order-14 residual R. Write U for
# R-N_R[h]. For a parentless R of inner degree 7 or 8, U is connected
# (each component has at least four vertices). All t neighbors of h
# inside R have nonempty U-trace. Among the nine neighbors of v, exactly
# s also see h, where 0<=s<=9-t. Both guards parked restrict the robber
# to U, even while the third cop uses the ENTIRE graph.
atlas=defaultdict(list)
for g in nx.graph_atlas_g():
    if len(g) in (5,6) and nx.is_connected(g):
        A=tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
        if not next(paths(A),None) and parked(A,len(A)): atlas[len(A)].append(A)

# Necessary conditions on multiplicities only. A single representative
# per present trace is used for local path and parked-roamer tests. Counts
# retain duplicates exactly; choosing <=k of a type does not identify
# their possible optional edges. A certificate of UNSAT here excludes
# every completion, but SAT is only an unresolved branch.
def prep(U):
    r=len(U); H=add(add(U,0),0); h=r; v=r+1; mask=(1<<r)-1
    t=13-r
    groups=[[],[],[]] # B sees h only, A sees v only, C sees both
    for g,root in enumerate((1<<h,1<<v,(1<<h)|(1<<v))):
        for x in range(1 if g==0 else 0,1<<r):
            m=x|root
            K=add(H,m)
            if not next(paths(K),None) and parked(K,r): groups[g].append(m)
    trace=tuple(x for group in groups for x in group)
    typ=tuple(i for i,group in enumerate(groups) for _ in group)
    opt={}
    for i,x in enumerate(trace):
        K=add(H,x)
        for j in range(i,len(trace)):
            y=trace[j]; q=0
            for e in (0,1):
                J=add(K,y|(e<<len(H)))
                if not next(paths(J),None) and parked(J,r): q|=1<<e
            opt[i,j]=opt[j,i]=q
    return H,trace,typ,opt

def search(U,info,s,seconds):
    H,trace,typ,opt=info
    r=len(U); t=13-r; size=(t,9-s,s); u=len(trace); mask=(1<<r)-1
    pool=IDPool(); L=[]
    for i,x in enumerate(trace):
        cap=size[typ[i]]
        if x&mask:
            cap=min(cap,min(9-U[j].bit_count() for j in bits(x&mask)))
        if typ[i]==0 and x&mask:
            cap=min(cap,min(t-U[j].bit_count() for j in bits(x&mask)))
        if not opt[i,i]: cap=min(cap,1)
        L.append([pool.id() for _ in range(max(0,cap))])
    S=Solver(name='g4')
    def atmost(xs,b,cond=()):
        if b<0: S.add_clause(list(cond))
        elif b<len(xs):
            for c in CardEnc.atmost(xs,b,vpool=pool,encoding=EncType.seqcounter).clauses:
                S.add_clause(list(cond)+c)
    def atleast(xs,b):
        if b>len(xs): S.add_clause([])
        elif b>0: S.append_formula(CardEnc.atleast(xs,b,vpool=pool,encoding=EncType.seqcounter).clauses)
    def literals(indices):
        return [v for i in indices for v in L[i]]
    for i,row in enumerate(L):
        for a,b in zip(row,row[1:]): S.add_clause([-b,a])
    for g,k in enumerate(size):
        xs=literals(i for i in range(u) if typ[i]==g)
        atmost(xs,k); atleast(xs,k)
    for j in range(r):
        atmost(literals(i for i,x in enumerate(trace) if x>>j&1),9-U[j].bit_count())
        atmost(literals(i for i,x in enumerate(trace) if typ[i]==0 and x>>j&1),t-U[j].bit_count())
    # In G-N[h], A-vertices with empty U-trace fold onto v, even as a
    # whole set: once the projected robber is caught on v, every exit from
    # a folded vertex lies in N[v]. The remaining connected component that
    # matters must have at least 10 vertices, or the two roamers win.
    atleast(literals(i for i,x in enumerate(trace) if typ[i]==1 and x&mask),9-r)
    for i,x in enumerate(trace):
        if not L[i]: continue
        for j in range(i):
            if L[j] and not opt[i,j]: S.add_clause([-L[i][0],-L[j][0]])
        forced=[j for j in range(u) if opt[i,j]==2 and j!=i]
        extra=L[i][1:] if opt[i,i]==2 else []
        atmost(literals(forced)+extra,9-x.bit_count(),[-L[i][0]])
        if typ[i]==0:
            atmost(literals(j for j in forced if typ[j]==0)+extra,
                   t-1-(x&mask).bit_count(),[-L[i][0]])
    # Validate that every required third-vertex distinguisher could still
    # exist, both in G (globally minimum) and in R (parentless). On the
    # marked base U both incidences are exact.
    for i,j in ((i,j) for i in range(r) for j in range(r) if i!=j):
        if not U[i]&~(U[j]|1<<j):
            S.add_clause([L[z][0] for z,x in enumerate(trace) if L[z] and typ[z]==0 and x>>i&1 and not x>>j&1])
    counts=Counter(); digest=sha256(); openex=None; start=monotonic()
    timer=Timer(seconds,S.interrupt);timer.daemon=True;timer.start()
    try:
        while monotonic()-start<seconds:
            ans=S.solve_limited(expect_interrupt=True)
            if ans is not True:
                return ('UNSAT' if ans is False else 'budget',dict(counts),digest.hexdigest()[:16],None)
            model=S.get_model()
            q=tuple(sum(model[y-1]>0 for y in row) for row in L)
            sel=[i for i,a in enumerate(q) if a]
            labels=[i for i,a in enumerate(q) for _ in range(a)]
            counts['models']+=1
            F=H
            for i in labels: F=add(F,trace[i])
            F=list(F); B=F[:]; b=len(H)
            for i,j in combinations(range(len(labels)),2):
                o=opt[labels[i],labels[j]]
                assert o
                for G,take in ((F,o==2),(B,bool(o&2))):
                    if take: G[b+i]|=1<<(b+j);G[b+j]|=1<<(b+i)
            # Universal joins sharpen when a third present trace requires
            # one of the two bits. Learn local clauses over counts, not full
            # labeled completions. Every three actual vertices are tried in
            # all permitted edge patterns with both fixed guards.
            @lru_cache(None)
            def tri(i,j,k):
                p=(i,j,k); permits=0
                for z in range(8):
                    if any(not (opt[p[a],p[c]]>>(z>>w&1)&1)
                           for w,(a,c) in enumerate(((0,1),(0,2),(1,2)))): continue
                    K=add(add(add(H,trace[i]),trace[j]|((z&1)<<b)),
                          trace[k]|(((z>>1)&3)<<b))
                    if not next(paths(K),None) and parked(K,r): permits|=1<<z
                return permits
            def negpre(p):
                return [-L[i][c-1] for i,c in Counter(p).items()]
            fail=False
            ep=(170,204,240)
            for i,j,k in combinations(range(len(labels)),3):
                p=(labels[i],labels[j],labels[k])
                a=tri(*p)
                if not a:
                    S.add_clause(negpre(p));counts['triple cuts']+=1;fail=True;continue
                for w,(i0,j0) in enumerate(((i,j),(i,k),(j,k))):
                    I,J=b+i0,b+j0
                    if not a&~ep[w]: F[I]|=1<<J; F[J]|=1<<I
                    if not a&ep[w]: B[I]&=~(1<<J); B[J]&=~(1<<I)
            if fail: continue
            full=(1<<len(B))-1
            R=mask|(1<<r)|sum(1<<(b+j) for j,i in enumerate(labels) if typ[i]==0)
            why=''
            for i,f in enumerate(F):
                if f&~B[i] or f.bit_count()>9 or (R>>i&1 and (f&R).bit_count()>t):
                    why='degree/contradiction';break
            if not why:
                # The free cop's moves are only forced; robber always stays
                # inside U so all possible robber moves there are exact.
                if not parked(F,r): why='paired guards'
            if not why:
                for domain,limit in ((full,10),(R,4)):
                    for i in bits(domain):
                        rem=domain&~(F[i]|1<<i); must=rem&~B[i]
                        while rem&must:
                            m=rem&must; fr=reach=m&-m
                            while fr:
                                z=0
                                for j in bits(fr):z|=B[j]
                                fr=z&rem&~reach;reach|=fr
                            if reach.bit_count()<limit:why='small component';break
                            rem&=~reach
                        if why:break
                    if why:break
            if not why:
                openex=tuple((typ[i],trace[i]&mask,q[i]) for i in sel)
                return ('open relaxation',dict(counts),digest.hexdigest()[:16],openex)
            counts[why]+=1;digest.update(repr((q,why)).encode())
            clause=[]
            for i,n in enumerate(q):
                if n: clause.append(-L[i][n-1])
                if n<len(L[i]): clause.append(L[i][n])
            S.add_clause(clause)
        return 'budget',dict(counts),digest.hexdigest()[:16],None
    finally:
        timer.cancel();S.delete()

start=monotonic()
for r in (5,6):
    global_ledger=Counter(); detail=[]; tested=0; ex=None
    for j,U in enumerate(atlas[r]):
        if monotonic()-start>235: break
        t=13-r; info=prep(U)
        for s in range(10-t):
            if monotonic()-start>245: break
            status,counts,dig,example=search(U,info,s,2)
            detail.append((j,s,status,counts,dig));global_ledger[status]+=1;tested+=1
            if example and ex is None:ex=(U,s,example)
    print("24/9 paired roots, internal degree",13-r,"U classes",len(atlas[r]),
          "completed or attempted",tested,"of",len(atlas[r])*(10-(13-r)),
          "ledger",dict(global_ledger),"first noncertified multiset",ex,
          "detail",detail,"seconds",round(monotonic()-start,1),flush=True)
```
