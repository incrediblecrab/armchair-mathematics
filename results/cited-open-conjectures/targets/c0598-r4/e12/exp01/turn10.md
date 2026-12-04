```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from collections import defaultdict
from functools import reduce, lru_cache
from operator import or_
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(C(I,2)))
@lru_cache(None)
def lifts(I):
    return [sum(1<<j for i,j in enumerate(I) if z>>i&1) for z in range(1<<len(I))]
F1,F2=defaultdict(set),defaultdict(set)
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]): E[i]|=1<<j; E[j]|=1<<i
    F1[sig(E,range(5))].add(E[5]&31)
    F2[sig(E,range(4))].add((E[4]&15,E[5]&15,E[5]>>4&1))
def masks(A):
    U=set(range(1<<len(A)))
    for I in C(range(len(A)),5):
        S=sig(A,I)
        if S in F1:
            L=lifts(I); bad={L[z] for z in F1[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)
def badpairs(A,Z):
    bad=defaultdict(int)
    for I in C(range(len(A)),4):
        S=sig(A,I)
        if S not in F2: continue
        L=lifts(I); d=defaultdict(list)
        for z in Z: d[z&L[-1]].append(z)
        for a,b,e in F2[S]:
            for z in d[L[a]]:
                for w in d[L[b]]: bad[z,w]|=1<<e
    return bad
def seed(q,L):
    A=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
    for z in (51,q,*L): A=add(A,z)
    return A
seeds=[(seed(q,L),s,t) for q,L,s,t in
       [(45,(118,),4,8),(45,(104,374),8,9),(45,(120,374),8,9),(57,(124,374),8,9)]]

def test(A,S,T,H):
    n=len(A); U=(1<<n)-1; out=U&~(A[6]|64|H)
    Z=masks(A); ban=badpairs(A,Z)
    types=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
           if not(h==0 and z&H or h==1 and z&out)]
    K=n+len(types)
    nb=[set(bits(a|1<<j)) for j,a in enumerate(A)]
    N=[set(v) for v in nb]+[{j} for j in range(n,K)]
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
        def can(i,j,e):
            if min(i,j)<n: return i!=j and (j in N[i])==e
            return (j in N[i]) if e else not ban[types[i-n][0],types[j-n][0]]&1
        sides={}
        for side,size in ((2,4),(1,3)):
            deficit=size-sum(A[i]&3==side for i in bits(H))
            ids=sides[side]=[i for i,(z,h) in enumerate(types,n) if h==1 and z&3==side]
            if deficit<0: return False,{}
            vs=[use[i] for i in ids]
            if deficit: put(vs)
            if len(vs)>deficit:
                for cl in CardEnc.atmost(vs,bound=deficit,vpool=pool).clauses: put(cl)
        rows=list(CR(range(n),3)); ix={c:i for i,c in enumerate(rows)}
        idx=lambda *c:ix[tuple(sorted(c))]
        dests={}
        def dest(c):
            c=tuple(sorted(c))
            if c not in dests:
                L=[nb[i] if i<n else bits(types[i-n][0]) for i in c]
                dests[c]={idx(*d) for d in product(*L)}
            return dests[c]
        W=[]; pre=[]
        for c in rows:
            safe=set(range(K))-set.union(*(N[j] for j in c))
            row={i:var() for i in safe}; W.append(row); d={}
            for i,v in row.items():
                if i>=n: put([-v,use[i]])
            for i,ns in enumerate(N):
                opts=[row[j] for j in ns&safe]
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
        for c,i in [((6,0,1),3),((0,1,2),4),((1,2,3),5),((1,0,7),S),((0,7,3),T)]:
            put([W[idx(*c)][i]])
        mix={}
        def state(c,i):
            key=tuple(sorted(c)),i
            if key[0][-1]<n: return W[idx(*c)].get(i)
            if any(not can(j,i,False) for j in c): return None
            if key not in mix:
                v=mix[key]=var(); oblig(v,c,i)
                if i>=n: put([-v,use[i]])
            return mix[key]

        # Each touching vertex's relay, together with the FIXED relay
        # on the opposite side, must induce one of the four surviving
        # role-labelled templates. In particular S=s is an equality,
        # not a choice to discard edges between two distinct vertices.
        for side in (1,2):
            a,b=(1,0) if side==2 else (0,1)
            opposite=(7,S,T) if side==2 else (2,4,5)
            anchors=(6,1,0,3)+opposite
            for p in list(bits(H))+sides[side]:
                if p<n and (A[p]&3!=side or not A[p]&8): continue
                if p>=n and not types[p-n][0]&8: continue
                choices=set()
                for B,S0,T0 in seeds:
                    fixed=(6,1,0,3)+((7,S0,T0) if side==2 else (2,4,5))
                    parts=(2,4,5) if side==2 else (7,S0,T0)
                    def fits(i,u):
                        for j,v in zip(anchors,fixed):
                            if (i==j)!=(u==v): return False
                            if u!=v and not can(i,j,bool(B[u]>>v&1)): return False
                        return True
                    u,v,w=parts
                    if not fits(p,u): continue
                    ss=[j for j in N[3]&N[6]-{6} if fits(j,v) and can(j,p,False)]
                    tt=[j for j in N[b]&N[6]-{6} if fits(j,w) and can(j,p,False)]
                    if p in (2,7):
                        first,last=(4,5) if p==2 else (S,T)
                        ss=[j for j in ss if j==first]; tt=[j for j in tt if j==last]
                    for s in ss:
                        ws=state((a,b,p),s)
                        if not ws: continue
                        for t in tt:
                            if not can(s,t,True): continue
                            wt=state((a,p,3),t)
                            if wt: choices.add((ws,wt))
                gates=[]
                for ws,wt in choices:
                    g=var(); gates.append(g); put([-g,ws]); put([-g,wt])
                put(([-use[p]] if p>=n else [])+gates)
        if not sol.solve(): return False,{}
        # Find a deletion-minimal hitting set of further exclusive types.
        # Naming just one type from the set covers every genuine graph.
        hits={}
        for side,ids in sides.items():
            ass=[-use[i] for i in ids]
            if sol.solve(assumptions=ass): continue
            core=list(sol.get_core() or [])
            for k in core[:]:
                if k in core:
                    tmp=[v for v in core if v!=k]
                    if not sol.solve(assumptions=tmp): core=tmp
            hits[side]=[types[i-n][0] for i in ids if -use[i] in core]
        return True,hits

clock=monotonic()
for k,(A,S,T) in enumerate(seeds):
    ok,hits=test(A,S,T,140)
    print("seed",k,"SAT",ok,"mandatory hits x/y",hits,"sec",round(monotonic()-clock,1),flush=True)
    if not ok or not hits: continue
    side=min(hits,key=lambda a:len(hits[a]))
    for z in hits[side]:
        B=add(A,z)
        ok2,hits2=test(B,S,T,140|1<<len(A))
        print("  name",z,"SAT",ok2,"next hits",hits2,"sec",round(monotonic()-clock,1),flush=True)
```
