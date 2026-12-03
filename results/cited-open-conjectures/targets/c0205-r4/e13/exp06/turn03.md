```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
V = range(16)
ALL = 65535
g = tuple(i ^ 1 if i < 14 else i for i in V)
A, B = 255, 63 << 8
def vs(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b
def bits(it):
    return sum(1 << i for i in it)
def im(m,s):
    return bits(s[i] for i in vs(m))
def mate(e):
    return g[e[0]],g[e[1]]
def rep(e):
    return min(e,mate(e))

# Regenerate in this process: no dependency on a previous run's /tmp.
def pack(H,s,plant):
    row = [[i for i,(a,b) in enumerate(H) if a==u] for u,v in H]
    col = [[i for i,(a,b) in enumerate(H) if b==v] for u,v in H]
    mir = [H.index((s[u],s[v])) for u,v in H]
    fixed_inc = {i for u,v in H if s[u]==u and s[v]==v for i in (u,v)}
    cap = [9 if i==s[i] and i not in fixed_inc else 10 for i in range(len(s))]
    x = [1+(len(r)==1) for r in row]
    y = [1+(len(c)==1) for c in col]
    for j,(u,v) in enumerate(H):
        if j in plant:
            x[j],y[j] = 7,5
        elif u==s[u] and v!=s[v]:
            x[j] = max(x[j],5)
        elif v==s[v] and u!=s[u]:
            y[j] = max(y[j],5)
    while True:
        old = x[:],y[:]
        for j,(u,v) in enumerate(H):
            sx,sy = sum(x[t] for t in col[j]),sum(y[t] for t in row[j])
            if sx>cap[v] or sy>cap[u]:
                return False
            if j not in plant:
                xx = max(x[j],x[mir[j]],11-cap[u]+sy-y[j])
                yy = max(y[j],y[mir[j]],11-cap[v]+sx-x[j])
                x[j],y[j] = xx,yy
                if xx+yy>11:
                    return False
        if old==(x,y):
            return True

blocks = defaultdict(list)
def decorate(P,H,s,autos,ncomp):
    n = len(s)
    pairs = [(i,j) for i,j in enumerate(s) if i<j]
    F = bits(i for i,j in enumerate(s) if i==j)
    for m in range(1<<len(pairs)):
        a = bits(z for i in vs(m) for z in pairs[i])
        b = ((1<<n)-1) ^ (F|a)
        if a.bit_count()>8 or b.bit_count()>6 or any(im(a,t)<a for t in autos):
            continue
        plant = [j for j,(u,v) in enumerate(H) if a>>u&1 and b>>v&1]
        if len(plant) in (0,2) and pack(H,s,plant):
            blocks[F.bit_count()].append((n,P,H,s,a,len(plant),ncomp))

for n in range(1,10):
    for T in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        if n+sum(d==1 for i,d in T.degree)>11:
            continue
        autos = [tuple(t[i] for i in range(n)) for t in
                 nx.algorithms.isomorphism.GraphMatcher(T,T).isomorphisms_iter()]
        p0 = bits(i for i,c in nx.bipartite.color(T).items() if c)
        used = set()
        for P in (p0,((1<<n)-1)^p0):
            if P in used:
                continue
            used.update(im(P,t) for t in autos)
            G = [t for t in autos if im(P,t)==P]
            H = tuple((v,u) if P>>u&1 else (u,v) for u,v in T.edges)
            seen = set()
            for s in G:
                if s in seen or not 1<=sum(s[i]==i for i in range(n))<=2:
                    continue
                if any(s[s[i]]!=i for i in range(n)):
                    continue
                cent = []
                for t in G:
                    c = [0]*n
                    for i in range(n):
                        c[t[i]] = t[s[i]]
                    seen.add(tuple(c))
                    if tuple(c)==s:
                        cent.append(t)
                decorate(P,H,s,cent,1)
            if 2*n<=14:
                decorate(P|(P<<n),H+tuple((u+n,v+n) for u,v in H),
                         tuple(range(n,2*n))+tuple(range(n)),
                         [t+tuple(i+n for i in t) for t in G],2)

def normalize(bs):
    P=a=off=0
    H=[]; s=[]
    for n,p,h,t,m,_,_ in bs:
        P |= p<<off; a |= m<<off
        H.extend((u+off,v+off) for u,v in h)
        s.extend(i+off for i in t)
        off+=n
    fixed = [i for i in V if i==s[i]]
    b = ALL^(a|bits(fixed))
    u,v = next((u,v) for u,v in H if a>>u&1 and b>>v&1)
    order = []
    for z,shore in ((u,a),(v,b)):
        order.extend((z,s[z]))
        for i,j in enumerate(s):
            if i<j and shore>>i&1 and z not in (i,j):
                order.extend((i,j))
    order.extend(fixed)
    t = tuple(order.index(i) for i in V)
    return im(P,t),tuple(sorted((t[u],t[v]) for u,v in H))

def degree_screen(P,H):
    fixed_inc = {z for u,v in H if min(u,v)>=14 for z in (u,v)}
    def ok(i,j):
        return i!=j and not (i<8 and 8<=j<14) and min(i,j)<14
    lo=[0,0]; ex=[0,0]
    for i in V:
        p = P>>i&1
        part = list(vs(P if p else ALL^P))
        d = 6 if i>=14 and i not in fixed_inc else 5
        same_out = sum(ok(i,j) for j in part)
        same_in = sum(ok(j,i) for j in part)
        if d > (same_in+sum(v==i for u,v in H) if p else
                same_out+sum(u==i for u,v in H)):
            return False
        lo[p] += max(0,4-(same_out if p else same_in))
        ex[p] += d-4
    return max(4,*lo)+max(ex)<=len(H)

exchange = defaultdict(list)
for b in blocks[0]:
    exchange[b[0],b[4].bit_count(),b[5]].append(b)
cases=[]; packed=0
for base in [(b,) for b in blocks[2]]+list(combinations_with_replacement(blocks[1],2)):
    key = (16-sum(b[0] for b in base),8-sum(b[4].bit_count() for b in base),
           2-sum(b[5] for b in base))
    for ext in ([()] if key==(0,0,0) else [])+[(b,) for b in exchange.get(key,[])]:
        bs = base+ext
        p = sum(b[1].bit_count() for b in bs)
        if 16-sum(b[6] for b in bs)<4+max(p,16-p):
            continue
        packed+=1
        P,H = normalize(bs)
        if degree_screen(P,H):
            cases.append((P,H))
print("regenerated",packed,len(cases),Counter((P.bit_count(),len(H)) for P,H in cases),flush=True)
assert (packed,len(cases))==(227,42)

# Since ell=4 and r=0, each sole-crossing cut of a heavy arc satisfies
# X subset Q or Y subset P. Enumerate either pure shore WITHOUT symmetry
# restriction. For pure X, S intersect P is exactly N_H^+(X) minus {v}:
# N^+_{D-e}(X)=S since D-e is strongly 3-connected. Dual for pure Y.
def pure_cuts(P,H,e):
    u,v=e
    for rev in (False,True):
        part = P if rev else ALL^P
        src,dst = (v,u) if rev else (u,v)
        other = [(b,a) if rev else (a,b) for a,b in H if (a,b)!=e]
        sub = part
        while sub:
            if sub>>src&1:
                T = bits({b for a,b in other if sub>>a&1})
                rem = 3-T.bit_count()
                if not T>>dst&1 and rem>=0:
                    for R in combinations(vs(part^sub),rem):
                        S = T|bits(R)
                        opp = ALL^(sub|S)
                        yield (opp,S,sub) if rev else (sub,S,opp)
            sub = (sub-1)&part

Ds = [bits(t) for r in range(4) for t in combinations(V,r)]
assert len(Ds)==697
def reach(rows,live):
    seen=todo=live&-live
    while todo:
        b=todo&-todo
        todo^=b
        add=rows[b.bit_length()-1]&live&~seen
        todo|=add
        seen|=add
    return seen

def test(P,H):
    HS=set(H); Q=ALL^P
    assert len(HS)==13 and all(mate(e) in HS for e in H)
    assert {(u,v) for u,v in H if u<8 and 8<=v<14}=={(0,8),(1,9)}
    assert max(P.bit_count(),Q.bit_count())==9
    if A&P and B&Q:
        return "planted cut not pure",
    pool=IDPool()
    D={}
    for u in V:
        for v in V:
            if u==v:
                continue
            if (u,v) not in HS and ((u<8 and 8<=v<14) or
                    (Q>>u&1 and P>>v&1) or min(u,v)>=14):
                continue
            D[u,v]=pool.id(("arc",rep((u,v))))
    cnf=[[D[e]] for e in H]
    def bound(row,k,lower):
        if (lower and k<=0) or (not lower and k>=len(row)):
            return
        if (lower and k>len(row)) or (not lower and k<0):
            cnf.append([])
        else:
            func=CardEnc.atleast if lower else CardEnc.atmost
            cnf.extend(func(lits=row,bound=k,vpool=pool).clauses)
    for i in V:
        if i>g[i]:
            continue
        for direction in (0,1):
            low=bool(P>>i&1)==(direction==0)
            incident=[e for e in D if e[direction]==i]
            h=sum(e in HS for e in incident)
            row=sorted({D[e] for e in incident if e not in HS})
            mult=2 if i>=14 else 1
            assert len(incident)-h==mult*len(row)
            bound(row,((4 if low else 5)-h+mult-1)//mult,True)
            if low:
                bound(row,(4-h)//mult,False)
    L=[e for e in D if P>>e[0]&1 and Q>>e[1]&1 and e==rep(e)]
    for e in L:
        if max(e)>=14:
            cnf.append([-D[e]])
    L=[e for e in L if max(e)<14]
    bound([D[e] for e in L],2,True)
    bound([D[e] for e in L],2,False)
    for i in range(0,14,2):
        bound([D[e] for e in L if i in (e[0]&~1,e[1]&~1)],1,False)
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        if not sol.solve():
            return "degree and light matching",
        choices={}
        rows=[(u,v,a) for (u,v),a in D.items() if (u,v) not in HS]
        for e in sorted({rep(t) for t in H}-{(0,8)}):
            u,v=e
            opts={}
            for X,S,Y in pure_cuts(P,H,e):
                # Disjoint from a planted alternative at a shared end.
                if (v in (8,9) and X&A) or (u in (0,1) and Y&B):
                    continue
                if mate(e)!=e and ((v==g[v] and X&im(X,g)) or
                                   (u==g[u] and Y&im(Y,g))):
                    continue
                ban=frozenset(a for i,j,a in rows if X>>i&1 and Y>>j&1)
                opts.setdefault(ban,(X,S,Y))
            # If forbidding fewer arcs gives a witness, the larger ban
            # need not be encoded. All other witnesses remain independent.
            keep={}
            for ban in sorted(opts,key=lambda b:(len(b),sorted(b))):
                if not any(t<=ban for t in keep):
                    keep[ban]=opts[ban]
            choices[e]=keep
        counts=[]
        for e,opts in choices.items():
            feasible={}
            for b,cut in opts.items():
                if sol.solve(assumptions=[-a for a in b]):
                    feasible[b]=cut
            choices[e]=feasible
            counts.append(len(feasible))
        if min(counts)==0:
            return "individual pure witness",tuple(counts)
        selectors={}
        for e,opts in choices.items():
            sels={}
            for b,cut in opts.items():
                s=pool.id(("cut",e,cut))
                sels[s]=cut
                for a in b:
                    sol.add_clause([-s,-a])
            sol.add_clause(list(sels))
            selectors[e]=sels
        learned=set()
        loops=0
        while sol.solve():
            loops+=1
            model=set(sol.get_model())
            E={e for e,a in D.items() if a in model}
            out=[bits(v for i,v in E if i==u) for u in V]
            inc=[bits(u for u,j in E if j==v) for v in V]
            bad=set()
            for S in Ds:
                live=ALL^S
                X=reach(out,live)
                if X!=live:
                    bad.add((X,live^X))
                Y=reach(inc,live)
                if Y!=live:
                    bad.add((live^Y,Y))
            if bad:
                for X,Y in bad:
                    clause=tuple(sorted({a for (u,v),a in D.items() if X>>u&1 and Y>>v&1}))
                    if clause not in learned:
                        learned.add(clause)
                        sol.add_clause(list(clause))
                continue
            witnesses={}
            cuts={(0,8):(A^2,(3<<14)|2,B)}
            for e,ss in selectors.items():
                cuts[e]=next(c for a,c in ss.items() if a in model)
            for e,cut in cuts.items():
                witnesses[e]=cut
                if e!=mate(e):
                    witnesses[mate(e)]=tuple(im(m,g) for m in cut)
            for u,v in E-HS:
                if out[u].bit_count()==4:
                    X=1<<u; S=out[u]^(1<<v); Y=ALL^(X|S)
                else:
                    assert inc[v].bit_count()==4
                    Y=1<<v; S=inc[v]^(1<<u); X=ALL^(S|Y)
                witnesses[u,v]=(X,S,Y)
            assert all(min(out[i].bit_count(),inc[i].bit_count())==4 and
                       max(out[i].bit_count(),inc[i].bit_count())>4 for i in V)
            assert set(witnesses)==E
            for e,(X,S,Y) in witnesses.items():
                assert (X|S|Y)==ALL and not (X&S or Y&S or X&Y) and S.bit_count()==3
                assert {t for t in E if X>>t[0]&1 and Y>>t[1]&1}=={e}
            return "candidate",sorted(E),sorted(witnesses.items())
        return "joint" if not loops else "connectivity",loops,len(learned),tuple(counts)

hist=Counter()
records=[]
for j,(P,H) in enumerate(cases):
    ans=test(P,H)
    hist[P.bit_count(),ans[0]]+=1
    records.append(ans)
    print(j,P.bit_count(),ans,flush=True)
    if ans[0]=="candidate":
        break
print("stage by p:",sorted(hist.items()))
print("seconds",round(monotonic()-start,2))
```
