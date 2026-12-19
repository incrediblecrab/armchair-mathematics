```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Finish the pending (4,4) profile, then test (4,5) at cap 8.
# Keep the six remaining extras' B incidences completely variable in
# (4,5). In particular B need not be independent or free of clean anchors.
start=monotonic()
def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
ren=[[sum(1<<p[j] for j in bits(m)) for m in range(16)] for p in permutations(range(4))]
def marks(k): return [(0,1),(2,3)][:k]
def profiles(k,nx):
    mm=marks(k); near=[0]*4
    for i,j in mm: near[i]=1<<j; near[j]=1<<i
    pairm={(1<<i)|(1<<j) for i,j in mm}
    autos=[tr for tr in ren if {tr[m] for m in pairm}==pairm]
    layer={()}
    for a in range(4):
        nxt=set()
        for v in layer:
            pad=(0,)*(nx-len(v))+v
            for cnt in ([1] if near[a] else [1,2]):
                for ix in combinations(range(nx),cnt):
                    u=list(pad)
                    for i in ix: u[i]|=1<<a
                    nxt.add(tuple(sorted(x for x in u if x)))
        layer=nxt
    good=[]
    for col in layer:
        if col!=min(tuple(sorted(tr[x] for x in col)) for tr in autos): continue
        masks=[1,2,4,8]+list(col)+[0]*(nx-len(col)+5)
        if all(any(not (s|t)&(1<<a) and not (15&~((1<<a)|near[a]|s|t))
                   for s,t in combinations(masks,2)) for a in range(4)):
            good.append((0,)*(nx-len(col))+col)
    return sorted(good)

def check(q,k,col,seconds,other=None):
    n=24; cap=q+3; d=4+q
    A=range(4); B=range(4,d); O=range(d,n); X=range(2*d,n)
    V={ij:i+1 for i,ij in enumerate(combinations(range(n),2))}
    def e(i,j): return V[min(i,j),max(i,j)]
    fixed={}; C=[]; nv=len(V)
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        cs=[]
        for z in ls:
            if abs(z) in fixed:
                if fixed[abs(z)]==(z>0): return
            else: cs.append(z)
        C.append(cs)
    def card(vs,m,atleast=False):
        nonlocal nv
        f=(CardEnc.atleast if atleast else CardEnc.atmost)(vs,m,top_id=nv,
                                                            encoding=EncType.seqcounter)
        nv=max(nv,f.nv); C.extend(f.clauses)
    def lex(zs):
        pref=[]
        for x,y in zs:
            add(pref+[-x,y]); t=new()
            add(pref+[x,y,t]); add(pref+[-x,-y,t]); pref=[-t]
    for a,b in combinations(A,2): fixed[e(a,b)]=(a,b) in marks(k)
    for a,b in product(A,B): fixed[e(a,b)]=True
    for a,r in product(range(d),range(d,2*d)): fixed[e(a,r)]=r==a+d
    for a,r in product(A,X): fixed[e(a,r)]=bool(col[r-2*d]>>a&1)
    if other is not None:
        for i,j in combinations(B,2): fixed[e(i,j)]=False
    C.extend([v if t else -v] for v,t in fixed.items())
    for y in X: add([e(a,y) for a in range(d)])
    for i in range(n):
        vs=[e(i,j) for j in range(n) if i!=j]
        free=[v for v in vs if v not in fixed]
        room=cap-sum(fixed.get(v,False) for v in vs)
        if room<0: return 'degree',0
        if room<len(free): card(free,room)
    if other is not None:
        for m,count in Counter(other).items():
            ws=[]
            for x in X:
                w=new(); ws.append(w)
                for i,b in enumerate(B): add([-w,e(b,x) if m>>i&1 else -e(b,x)])
            card(ws,count,True)
        for x in range(2*d,n-1):
            if col[x-2*d]==col[x-2*d+1]: lex([(e(b,x),e(b,x+1)) for b in B])
    else:
        for b in range(4,d-1):
            lex([(e(b,x),e(b+1,x)) for x in X]+
                [(e(d+b,x),e(d+b+1,x)) for x in (*range(d,d+4),*X)])

    # A globally private x of a requires either an escaping induced
    # x-y-z or a hard component using at least two same-shore neighbors
    # of a. On A the latter is impossible, since internal edges match.
    # If two such neighbors ARE possible on B, allow that alternative.
    for a in range(d):
        sh,opp=(A,B) if a<4 else (B,A)
        x=d+a; opts=[]
        for i,j in combinations([u for u in sh if u!=a],2):
            if any(fixed.get(e(a,u)) is False for u in (i,j)): continue
            t=new(); opts.append(t); add([-t,e(a,i)]); add([-t,e(a,j)])
        for y,z in permutations([s for s in O if s!=x],2):
            if any(fixed.get(e(a,s)) for s in (y,z)): continue
            if any(all(fixed.get(v) is False for v in (e(a,u),e(u,y),e(u,z)))
                   for u in sh if u!=a): continue
            t=new(); opts.append(t)
            for v in (e(x,y),e(y,z),-e(x,z),-e(a,y),-e(a,z)): add([-t,v])
            for u in sh:
                if u!=a: add([-t,e(a,u),e(u,y),e(u,z)])
            missing=[]
            for b in opp:
                if fixed.get(e(b,y)) or fixed.get(e(b,z)): continue
                w=new(); missing.append(w)
                add([-w,-e(b,y)]); add([-w,-e(b,z)]); add([w,e(b,y),e(b,z)])
                for u in O:
                    if u in (x,y,z): continue
                    add([-t,-w,-e(b,u),e(a,u),e(x,u),e(y,u),e(z,u)])
                    add([-t,-w,-e(z,u),e(a,u),e(x,u),e(y,u),e(b,u)])
            C.append([-t]+missing)
        C.append(opts)
    G=[0]*n; P=[0]*n
    for (i,j),v in V.items():
        if fixed.get(v) is True: G[i]|=1<<j; G[j]|=1<<i
        if fixed.get(v) is not False: P[i]|=1<<j; P[j]|=1<<i
    outside=sum(1<<r for r in O)
    if any(not outside&~(G[a]|G[b]|G[h]|(1<<h)) for a,b,h in product(A,B,range(n))):
        return 'forced cover',0
    ij=tuple(combinations(range(6),2))
    def cut(path):
        return tuple(sorted((1 if j-i>1 else -1)*e(path[i],path[j])
                   for i,j in ij if e(path[i],path[j]) not in fixed))
    cuts=set()
    def seed(path,can,cost,u):
        if len(path)==6:
            if path[0]<path[-1]: cuts.add(cut(path))
            return
        i=path[-1]
        for j in bits(can&(P[i] if cost<2 else G[i])):
            c=cost+int(not (G[i]>>j&1))
            v=u+int(not (G[i]>>j&1))+sum(e(z,j) not in fixed for z in path[:-1])
            if c==2 and v>5: continue
            seed(path+[j],can&~G[i]&~(1<<j),c,v)
    for i in range(n): seed([i],((1<<n)-1)^(1<<i),0,0)
    C.extend(cuts)
    def solve(S,until):
        models=0
        while monotonic()<until:
            S.conf_budget(500); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',models
            pos={v for v in S.get_model() if v>0}
            adj=[0]*n; models+=1
            for (i,j),v in V.items():
                if v in pos: adj[i]|=1<<j; adj[j]|=1<<i
            batch=set()
            def walk(path,can):
                if len(path)==6:
                    if path[0]<path[-1]: batch.add(cut(path))
                    return
                nbr=adj[path[-1]]
                for j in bits(can&nbr):
                    walk(path+[j],can&~nbr)
                    if len(batch)>=350: break
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if len(batch)>=350: break
            if not batch: return adj,models
            for cl in batch: S.add_clause(cl)
        return 'budget',models
    stop=min(start+270,monotonic()+seconds)
    with Solver(name='cadical195',bootstrap_with=C) as S:
        ans,k0=solve(S,min(stop,monotonic()+1.3))
        if ans=='UNSAT': return 'local UNSAT',k0
        C.clear()
        K={(h,r):new() for h in range(n) for r in O}
        T={(h,r):new() for h in range(n) for r in O}
        for h in range(n):
            C.append([K[h,r] for r in O])
            for r in O:
                add([-K[h,r]]+([] if h==r else [-e(h,r)]))
                opts={b:[] for b in B}
                for s in O:
                    if s==r: w=K[h,s]
                    else:
                        w=new(); C.extend(([-w,K[h,s]],[-w,e(r,s)]))
                    for b in B:
                        v=e(b,s)
                        if fixed.get(v) is True: continue
                        if v in fixed: z=w
                        else:
                            z=new(); C.extend(([-z,w],[-z,-v]))
                        opts[b].append((s,z))
                for a,b in product(A,B):
                    C.append([-T[h,r]]+[z for s,z in opts[b] if not fixed[e(a,s)]])
                for g in range(n): add([-K[g,r],T[h,r]]+([] if h==g else [-e(g,h)]))
        S.append_formula(C)
        ans,k1=solve(S,stop)
        if isinstance(ans,list):
            print("P6-free restricted survivor ONLY; adjacency",ans,flush=True)
            return 'restricted survivor',k0+k1
        return ('kernel UNSAT' if ans=='UNSAT' else ans),k0+k1

pending=profiles(0,8)[17]
print("last (4,4) profile on each shore",pending,check(4,0,pending,22,pending),flush=True)
jobs=[(k,i,c) for k in range(3) for i,c in enumerate(profiles(k,6))]
print("(4,5) marked four-shores",len(jobs),flush=True)
tally=Counter(); visits=0; left=[]
for k,i,c in jobs:
    ans,m=check(5,k,c,3.8) if monotonic()<start+268 else ('not run',0)
    tally[ans]+=1; visits+=m
    if ans in ('budget','not run','restricted survivor'): left.append((k,i,c))
print("(4,5) totals",dict(tally),"model visits",visits,"unfinished",left)
```
