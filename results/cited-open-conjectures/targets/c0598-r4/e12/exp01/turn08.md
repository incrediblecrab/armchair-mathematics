```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import reduce
from operator import or_
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def union(it): return reduce(or_,it,0)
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
def choices(A,on,off):
    for i,z in enumerate(A):
        if not (1<<i)&(on|off) and z&on==on and not z&off: yield A,i
    for z in masks(A):
        if z&on==on and not z&off: yield add(A,z),len(A)
def lower(A,v,x,y,r):
    H=1<<r; U=((1<<len(A))-1)&~(1<<v|A[v])
    while True:
        t=H|U&union(A[j] for j in bits(H))
        if t==H: break
        H=t
    return ((H&A[x]&~A[y]).bit_count(),(H&A[y]&~A[x]).bit_count())

# The first named p may be chosen on the larger side, since both sides
# touch r. Thus column (5,2), zero throughout turn 7, already excludes
# that entire split. For (4,3) name the reverse pair S,T for q. Turn 7
# requires s,t,S,T adjacent to v, every opposite touch adjacent to t,
# and every same-side touch adjacent to T (by applying it to q).
def test(A,S,T):
    n=len(A); H=(1<<2)|8|128
    assert (((1<<n)-1)&~(64|A[6]))==H
    Z=masks(A); ban=badpairs(A,Z)
    types=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
           if not (h==0 and z&H)
           and not (h==1 and z&8 and z&3==1 and not z&32)
           and not (h==1 and z&8 and z&3==2 and not z&(1<<T))]
    K=n+len(types)
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,K)]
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
        def nonedge(i,j):
            if i==j: return False
            if min(i,j)<n: return j not in N[i]
            return not ban[types[i-n][0],types[j-n][0]]&1
        for side,remaining in ((2,3),(1,2)):
            V=[use[i] for i,(z,h) in enumerate(types,n) if h==1 and z&3==side]
            if len(V)>remaining:
                for cl in CardEnc.atmost(V,bound=remaining,vpool=pool).clauses: put(cl)
        rows=list(cr(range(n),3)); ix={c:i for i,c in enumerate(rows)}
        def idx(c): return ix[tuple(sorted(c))]
        named=[list(bits(a|1<<i)) for i,a in enumerate(A)]
        dests={}
        def dest(c):
            c=tuple(sorted(c))
            if c not in dests:
                L=[named[i] if i<n else list(bits(types[i-n][0])) for i in c]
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
                opts=[row[j] for j in ns if j in row]
                if len(opts)==1: d[i]=opts[0]
                elif opts:
                    d[i]=var(); put([-d[i]]+opts)
            pre.append(d)
        def obligations(v,c,i):
            ds={pre[k].get(i,0) for k in dest(c)}
            if 0 in ds: put([-v])
            else:
                for q in ds:
                    if q!=v: put([-v,q])
        for c,row in zip(rows,W):
            for i,v in row.items(): obligations(v,c,i)
        watch=[((6,0,1),3),((0,1,2),4),((1,2,3),5),
               ((1,0,7),S),((0,7,3),T)]
        for c,i in watch: put([W[idx(c)][i]])
        extra={}
        def state(c,i):
            if max(c)<n: return W[idx(c)].get(i)
            key=tuple(sorted(c)),i
            if key not in extra:
                v=extra[key]=var(); obligations(v,c,i)
                if i>=n: put([-v,use[i]])
            return extra[key]
        ext=N[6]-{6}
        touches=[(2,2),(7,1)]+[(i,z&3) for i,(z,h) in enumerate(types,n)
                               if h==1 and z&8 and z&3 in (1,2)]
        for p,side in touches:
            a,b=(1,0) if side==2 else (0,1)
            branches=[]
            for s in (ext&N[3])-N[a]-N[b]-{3,p}:
                if not nonedge(p,s): continue
                ws=state((a,b,p),s)
                if not ws: continue
                opts=[]
                for t in (ext&N[s]&N[b])-N[a]-N[3]-{b,s,p}:
                    if not nonedge(p,t): continue
                    missing=[u for u,k in touches if k!=side and u not in N[t]]
                    if any(u<n for u in missing): continue
                    wt=state((a,p,3),t)
                    if not wt: continue
                    if missing:
                        f=var(); put([-f,wt])
                        for u in missing: put([-f,-use[u]])
                        opts.append(f)
                    else: opts.append(wt)
                if opts:
                    f=var(); branches.append(f); put([-f,ws]); put([-f]+opts)
            put(([-use[p]] if p>=n else [])+branches)
        return sol.solve()

cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
base=add(cycle,51)
clock=monotonic()
for qm in (41,45,57,61):
    A=add(base,qm); hist=Counter(); survivors=[]; rot=Counter()
    for B,S in choices(A,8|64,3|128):
        for D,T in choices(B,(1<<S)|2|4|64,1|128|8):
            ok=test(D,S,T); hist[len(D),ok]+=1
            r=tuple(lower(D,*z) for z in ((1,0,2,4),(2,1,3,5),(0,1,7,S),(7,0,3,T)))
            rot[r]+=1
            if ok:
                survivors.append((S,T,tuple(D[j]&((1<<j)-1) for j in range(8,len(D))),r))
    print("q-mask",qm,"by (order,SAT)",sorted(hist.items()),
          "rotated named split ranges",[(min(k[i] for k in rot),max(k[i] for k in rot)) for i in range(4)],
          "survivors (S,T,added masks,lower splits)",survivors,
          "seconds",round(monotonic()-clock,1),flush=True)
```
