```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from collections import defaultdict
from functools import reduce
from operator import or_
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def union(it): return reduce(or_,it,0)
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(cb(I,2)))
def checks():
    f,g=defaultdict(set),defaultdict(set)
    for P in permutations(range(6)):
        if P[0]>P[-1]: continue
        A=[0]*6
        for i,j in zip(P,P[1:]): A[i]|=1<<j; A[j]|=1<<i
        f[sig(A,range(5))].add(A[5]&31)
        g[sig(A,range(4))].add((A[4]&15,A[5]&15,A[5]>>4&1))
    return f,g
F,G=checks()
def lifts(I): return [sum(1<<j for i,j in enumerate(I) if m>>i&1) for m in range(1<<len(I))]
def masks(A):
    U=set(range(1<<len(A)))
    for I in cb(range(len(A)),5):
        S=sig(A,I)
        if S not in F: continue
        L=lifts(I); bad={L[z] for z in F[S]}
        U={m for m in U if m&L[-1] not in bad}
    return sorted(U)
def forb(A,Z):
    bad=defaultdict(int)
    for I in cb(range(len(A)),4):
        S=sig(A,I)
        if S not in G: continue
        L=lifts(I); groups=defaultdict(list)
        for z in Z: groups[z&L[-1]].append(z)
        for a,b,e in G[S]:
            for z in groups[L[a]]:
                for w in groups[L[b]]: bad[z,w]|=1<<e
    return bad
def comp(A,v,r):
    U=((1<<len(A))-1)&~(1<<v|A[v]); H=1<<r
    assert H&U
    while True:
        t=H|U&union(A[i] for i in bits(H))
        if t==H: return t
        H=t
def statuses(A):
    free=((1<<len(A))-1)&~(64|A[6])
    U=free; parts=[]
    while U:
        P=comp(A,6,next(bits(U))); parts.append(P); U&=~P
    for m in range(1<<len(parts)):
        H=union(parts[i] for i in bits(m))
        if H&8: yield H
def lower(A,v,x,y,r):
    H=comp(A,v,r)
    return ((H&A[x]&~A[y]).bit_count(),(H&A[y]&~A[x]).bit_count())

def test(A,H):
    n=len(A); U=(1<<n)-1; out=U&~(A[6]|64|H)
    Z=masks(A); bad=forb(A,Z)
    T=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
       if not(h==1 and z&out or h==0 and z&H)]
    K=n+len(T)
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,K)]
    occ=IDPool()
    var=occ.id
    with Solver(name='cadical195') as sol:
        put=sol.add_clause
        use=[0]*n+[var() for _ in T]
        for i,(z,h) in enumerate(T,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(T,n):
                ban=bad[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and ban==3: put([-use[i],-use[j]])
                if not ban&2: N[i].add(j)
        def nonedge(i,j):
            if i==j: return False
            if min(i,j)<n: return j not in N[i]
            return not bad[T[i-n][0],T[j-n][0]]&1
        rows=list(cr(range(n),3)); ix={c:i for i,c in enumerate(rows)}
        idx=lambda *c:ix[tuple(sorted(c))]
        named=[list(bits(A[i]|1<<i)) for i in range(n)]
        W=[]; pre=[]; reached={}
        def dest(c):
            key=tuple(sorted(c))
            if key not in reached:
                choices=[named[i] if i<n else list(bits(T[i-n][0])) for i in key]
                reached[key]=set(idx(*d) for d in product(*choices))
            return reached[key]
        for c in rows:
            unsafe=set.union(*(N[j] for j in c))
            row={i:var() for i in range(K) if i not in unsafe}
            W.append(row); d={}
            for i,v in row.items():
                if i>=n: put([-v,use[i]])
            for i,ns in enumerate(N):
                opts=[row[j] for j in ns if j in row]
                if not opts: continue
                if len(opts)==1: d[i]=opts[0]
                else:
                    d[i]=var(); put([-d[i]]+opts)
            pre.append(d)
        def obligations(v,c,i):
            ds={pre[k].get(i,0) for k in dest(c)}
            if 0 in ds: put([-v])
            else:
                for q in ds:
                    if q!=v: put([-v,q])
        for c,ws in zip(rows,W):
            for i,v in ws.items(): obligations(v,c,i)
        for c,i in [((6,0,1),3),((0,1,2),4),((1,2,3),5)]:
            put([W[idx(*c)][i]])
        # For a touching vertex of unnamed type, both relay rows must also
        # survive every move sending its cop back to a named neighbor.
        extra={}
        def state(c,i):
            if max(c)<n: return W[idx(*c)].get(i)
            key=tuple(sorted(c)),i
            if key not in extra:
                v=extra[key]=var(); obligations(v,c,i)
                if i>=n: put([-v,use[i]])
            return extra[key]
        exterior=var()
        ext=N[6]-{6}
        touch=[(j,A[j]&3) for j in bits(H) if A[j]&8 and A[j]&3 in (1,2)]
        touch += [(j,z&3) for j,(z,h) in enumerate(T,n) if h==1 and z&8 and z&3 in (1,2)]
        for p,side in touch:
            a,b=(1,0) if side==2 else (0,1)
            branches=[]
            for s in N[3]-N[a]-N[b]-{3,p}:
                if not nonedge(p,s): continue
                ws=state((a,b,p),s)
                if not ws: continue
                opts=[]; eopts=[]
                for t in (N[s]&N[b])-N[a]-N[3]-{b,s,p}:
                    if not nonedge(p,t): continue
                    wt=state((a,p,3),t)
                    if wt:
                        opts.append(wt)
                        if t in ext: eopts.append(wt)
                if opts:
                    v=var(); branches.append(v)
                    put([-v,ws]); put([-v]+opts)
                    put([-exterior,-v]+(eopts if s in ext else []))
            put(([-use[p]] if p>=n else [])+branches)
        ans=[]
        for sx,sy in ((5,2),(4,3),(3,4),(2,5)):
            g=var()
            for bit,bound in ((2,sx),(1,sy)):
                bound-=sum((A[j]&3)==bit for j in bits(H))
                L=[use[i] for i,(z,h) in enumerate(T,n) if h==1 and z&3==bit]
                if bound<0: put([-g])
                elif bound<len(L):
                    for cl in CardEnc.atmost(L,bound=bound,vpool=occ,encoding=EncType.seqcounter).clauses:
                        put([-g]+cl)
            raw=sol.solve(assumptions=[g,-exterior])
            forced=raw and sol.solve(assumptions=[g,exterior])
            ans.append(2 if forced else int(raw))
        return tuple(ans)

cyc=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
start=monotonic()
for vm in (35,19,51):
    base=add(cyc,vm)
    for qm in masks(base):
        if qm&75!=9: continue
        A=add(base,qm)
        print("v,q",vm,qm,"rotated named lower bounds",
              lower(A,1,0,2,4),lower(A,2,1,3,5),
              "H : results (0 UNSAT, 1 SAT only unrestricted, 2 SAT also both exterior)",
              [(H,test(A,H)) for H in statuses(A)],"sec",round(monotonic()-start,1),flush=True)
```
