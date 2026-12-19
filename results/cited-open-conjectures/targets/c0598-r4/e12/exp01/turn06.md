```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import reduce
from operator import or_
from collections import defaultdict, Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        u=m&-m; yield u.bit_length()-1; m-=u
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(C(I,2)))
def lift(I,z):
    return sum(1<<j for i,j in enumerate(I) if z>>i&1)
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
        if S not in F1: continue
        mi=sum(1<<i for i in I); bad={lift(I,z) for z in F1[S]}
        U={m for m in U if m&mi not in bad}
    return sorted(U)
def incompat(A,Z):
    bad=defaultdict(int)
    for I in C(range(len(A)),4):
        S=sig(A,I)
        if S not in F2: continue
        mi=sum(1<<i for i in I); d=defaultdict(list)
        for z in Z: d[z&mi].append(z)
        M=[lift(I,i) for i in range(16)]
        for a,b,e in F2[S]:
            for z in d[M[a]]:
                for w in d[M[b]]:
                    bad[z,w]|=1<<e
    return bad
def statuses(A):
    U=((1<<len(A))-1)&~(A[6]|64)
    parts=[]
    while U:
        H=U&-U
        while True:
            K=H|reduce(or_,(A[i]&U for i in bits(H)),0)
            if K==H: break
            H=K
        parts.append(H); U^=H
    mandatory=next(k for k in parts if k&8)
    for h in range(1<<len(parts)):
        H=sum(k for i,k in enumerate(parts) if h>>i&1)
        if H&mandatory: yield H
def test(A,H,watch):
    n=len(A); U=(1<<n)-1; out=U&~(A[6]|64|H)
    Z=masks(A); bad=incompat(A,Z)
    T=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
       if not (h==1 and z&out or h==0 and z&H)]
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,n+len(T))]
    K=len(N)
    rows=list(CR(range(n),3)); ix={c:i for i,c in enumerate(rows)}
    idx=lambda c:ix[tuple(sorted(c))]
    V=IDPool()
    with Solver(name='cadical195') as sol:
        put=sol.add_clause
        use=[None]*n+[V.id(('u',i)) for i in range(n,K)]
        for i,(z,h) in enumerate(T,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(T,n):
                ban=bad[z,w] | (2 if {g,h}=={0,1} else 0)
                if i<j and ban==3: put([-use[i],-use[j]])
                if ban&2==0: N[i].add(j)
        W=[]; pre=[]
        for c in rows:
            unsafe=set.union(*(N[j] for j in c))
            row={i:V.id(('w',c,i)) for i in range(K) if i not in unsafe}
            W.append(row); d={}
            for i,v in row.items():
                if i>=n: put([-v,use[i]])
            for i,ns in enumerate(N):
                opts=[row[j] for j in ns if j in row]
                if not opts: continue
                if len(opts)==1: d[i]=opts[0]
                else:
                    d[i]=V.id(('d',c,i)); put([-d[i]]+opts)
            pre.append(d)
        for c,w in zip(rows,W):
            moves={idx(d) for d in product(*(bits(A[j]|1<<j) for j in c))}
            for i,v in w.items():
                deps={pre[k].get(i,0) for k in moves}
                if 0 in deps: put([-v])
                else:
                    for q in deps:
                        if q!=v: put([-v,q])
        for c,i in watch: put([W[idx(c)][i]])
        # Require a touching vertex on each original side, including named witnesses.
        for bit in (1,2):
            if not any((A[j]&3)==bit and A[j]&8 for j in bits(H)):
                put([use[i] for i,(z,h) in enumerate(T,n) if h==1 and z&3==bit and z&8])
        # Every present touching type must have a pair of simultaneously supported
        # reply types. A forbidden edge/nonedge invalidates that choice of endpoints.
        def allowed(i,j,e):
            if i==j: return False
            if i>j: return allowed(j,i,e)
            if i<n: return ((j in N[i])==bool(e))
            z,h=T[i-n]; w,g=T[j-n]
            return not bad[z,w]&(1<<e) and not(e and {h,g}=={0,1})
        for i,(z,h) in enumerate(T,n):
            if h!=1 or z&3 not in (1,2) or not z&8: continue
            a,b=(1,0) if z&3==2 else (0,1)
            opts=[]
            for s in N[3]-N[a]-N[b]-{3,i}:
                if not allowed(i,s,0): continue
                for t in (N[s]&N[b])-N[a]-N[3]-{b,i,s}:
                    if not allowed(i,t,0): continue
                    req=[use[j] for j in (s,t) if j>=n]
                    if not req: opts=None; break
                    if len(req)==1: opts.append(req[0])
                    else:
                        f=V.id(('pair',s,t))
                        for v in req: put([-f,v])
                        opts.append(f)
                if opts is None: break
            if opts is not None: put([-use[i]]+opts)
        answers=[]
        for sx,sy in ((5,2),(4,3),(3,4),(2,5)):
            g=V.id(('split',sx,sy))
            for bit,bound in ((2,sx),(1,sy)):
                bound-=sum((A[j]&3)==bit for j in bits(H))
                L=[use[i] for i,(z,h) in enumerate(T,n) if h==1 and z&3==bit]
                if bound<0: put([-g])
                elif bound<len(L):
                    for cl in CardEnc.atmost(L,bound=bound,vpool=V,encoding=EncType.seqcounter).clauses:
                        put([-g]+cl)
            answers.append(int(sol.solve(assumptions=[g])))
        return tuple(answers)
cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
watch=[((6,0,1),3),((0,1,2),4),((1,2,3),5)]
for vm in (35,19,51):
    base=add(cycle,vm)
    ans=Counter()
    for qm in masks(base):
        if qm&75!=9: continue
        A=add(base,qm)
        for H in statuses(A):
            ans[test(A,H,watch)]+=1
    print("vm",vm,"opposite-touch named, common postfixed support; status branches",
          sorted(ans.items()),flush=True)
```
