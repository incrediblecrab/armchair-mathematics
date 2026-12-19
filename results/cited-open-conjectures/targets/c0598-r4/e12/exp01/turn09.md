```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import reduce
from operator import or_
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(cb(I,2)))
def lifts(I):
    return [sum(1<<j for i,j in enumerate(I) if z>>i&1) for z in range(1<<len(I))]
F1,F2=defaultdict(set),defaultdict(set)
for path in permutations(range(6)):
    if path[0]>path[-1]: continue
    E=[0]*6
    for i,j in zip(path,path[1:]): E[i]|=1<<j; E[j]|=1<<i
    F1[sig(E,range(5))].add(E[5]&31)
    F2[sig(E,range(4))].add((E[4]&15,E[5]&15,E[5]>>4&1))
def masks(A):
    U=set(range(1<<len(A)))
    for I in cb(range(len(A)),5):
        S=sig(A,I)
        if S in F1:
            L=lifts(I); bad={L[z] for z in F1[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)
def badpairs(A,Z):
    bad=defaultdict(int)
    for I in cb(range(len(A)),4):
        S=sig(A,I)
        if S not in F2: continue
        L=lifts(I); d=defaultdict(list)
        for z in Z: d[z&L[-1]].append(z)
        for a,b,e in F2[S]:
            for z in d[L[a]]:
                for w in d[L[b]]: bad[z,w]|=1<<e
    return bad

def run(q,extra,S,T):
    A=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
    for z in (51,q,*extra): A=add(A,z)
    n=len(A); H=140
    assert (((1<<n)-1)&~(64|A[6]))==H
    Z=masks(A); ban=badpairs(A,Z)
    types=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
           if not (h==0 and z&H)
           and not (h==1 and z&8 and z&3==1 and not z&32)
           and not (h==1 and z&8 and z&3==2 and not z&(1<<T))]
    K=n+len(types)
    nb=[set(bits(a|1<<j)) for j,a in enumerate(A)]
    N=nb.copy()
    N=[set(v) for v in N]+[{j} for j in range(n,K)]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        put=sol.add_clause; var=pool.id
        use=[0]*n+[var() for _ in types]
        for i,(z,h) in enumerate(types,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(types,n):
                b=ban[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and b==3: put([-use[i],-use[j]])
                if not b&2: N[i].add(j)
        def canmiss(i,j):
            if min(i,j)<n: return j not in N[i]
            return not ban[types[i-n][0],types[j-n][0]]&1
        excl=[]
        for side,remaining in ((2,3),(1,2)):
            V=[i for i,(z,h) in enumerate(types,n) if h==1 and z&3==side]
            excl+=V
            if len(V)>remaining:
                for cl in CardEnc.atmost([use[i] for i in V],bound=remaining,vpool=pool).clauses: put(cl)
        rows=list(cr(range(n),3)); ix={c:i for i,c in enumerate(rows)}
        idx=lambda c:ix[tuple(sorted(c))]
        dests={}
        def dest(c):
            c=tuple(sorted(c))
            if c not in dests:
                L=[nb[i] if i<n else bits(types[i-n][0]) for i in c]
                dests[c]={idx(d) for d in product(*L)}
            return dests[c]
        W=[]; pre=[]
        for c in rows:
            unsafe=set.union(*(N[j] for j in c))
            row={i:var() for i in range(K) if i not in unsafe}
            W.append(row); d={}
            for i,v in row.items():
                if i>=n: put([-v,use[i]])
            for i,ns in enumerate(N):
                opts=[row[j] for j in ns&row.keys()]
                if len(opts)==1: d[i]=opts[0]
                elif opts:
                    d[i]=var(); put([-d[i]]+opts)
            pre.append(d)
        def oblig(v,c,i):
            ds={pre[k].get(i,0) for k in dest(c)}
            if 0 in ds: put([-v])
            else:
                for w in ds:
                    if w!=v: put([-v,w])
        for c,row in zip(rows,W):
            for i,v in row.items(): oblig(v,c,i)
        watch=[((6,0,1),3),((0,1,2),4),((1,2,3),5),
               ((1,0,7),S),((0,7,3),T)]
        for c,i in watch: put([W[idx(c)][i]])
        mix={}
        def state(c,i):
            c=tuple(sorted(c))
            if c[-1]<n: return W[idx(c)].get(i)
            if any(not canmiss(j,i) for j in c): return None
            if (c,i) not in mix:
                v=mix[c,i]=var(); oblig(v,c,i)
                if i>=n: put([-v,use[i]])
            return mix[c,i]
        ext=N[6]-{6}
        touches=[(2,2),(7,1)]+[(i,types[i-n][0]&3) for i in excl if types[i-n][0]&8]
        for p,side in touches:
            a,b=(1,0) if side==2 else (0,1)
            branches=[]
            for s in (ext&N[3])-N[a]-N[b]-{3,p}:
                ws=state((a,b,p),s)
                if not ws: continue
                opts=[]
                for t in (ext&N[s]&N[b])-N[a]-N[3]-{b,s,p}:
                    wt=state((a,p,3),t)
                    if not wt: continue
                    missing=[u for u,k in touches if k!=side and u not in N[t]]
                    if any(u<n for u in missing): continue
                    if missing:
                        f=var(); put([-f,wt])
                        for u in missing: put([-f,-use[u]])
                        opts.append(f)
                    else: opts.append(wt)
                if opts:
                    f=var(); branches.append(f); put([-f,ws]); put([-f]+opts)
            put(([-use[p]] if p>=n else [])+branches)

        # A present type can be occupied by a cop, not just by the robber.
        # Probe from each compulsory row, and require every all-named
        # retreat to have a reply. Probe further types only when selected.
        # Anonymous twins of the probed cop remain available to the robber.
        def probe(z):
            for c,i in watch:
                landing=set()
                for j,u in enumerate(c):
                    if z not in N[u]: continue
                    a,b=c[:j]+c[j+1:]
                    landing.update(tuple(sorted((e,f))) for e,f in product(nb[a],nb[b]))
                for a,b in landing:
                    opts=[]
                    for s in N[i]-N[a]-N[b]:
                        w=state((a,b,z),s)
                        if w: opts.append(w)
                    put([-use[z]]+opts)

        seen=set(); calls=Counter()
        for phase in ('baseline','exclusive','all'):
            permitted=set() if phase=='baseline' else set(excl) if phase=='exclusive' else set(range(n,K))
            while True:
                calls[phase]+=1
                sat=sol.solve()
                if not sat: break
                model=set(sol.get_model())
                need=[i for i in sorted(permitted-seen) if use[i] in model]
                if not need: break
                for i in need: probe(i)
                seen.update(need)
            print("seed",q,extra,"phase",phase,"SAT",sat,"calls",calls[phase],
                  "probed",len(seen),"mixed states",len(mix),
                  "selected exclusive (side,mask)",
                  sorted((types[i-n][0]&3,types[i-n][0]) for i in excl if sat and use[i] in model),
                  "sec",round(monotonic()-clock,1),flush=True)
            if not sat: break
clock=monotonic()
for args in ((45,(118,),4,8),(45,(104,374),8,9),(45,(120,374),8,9),(57,(124,374),8,9)):
    run(*args)
```
