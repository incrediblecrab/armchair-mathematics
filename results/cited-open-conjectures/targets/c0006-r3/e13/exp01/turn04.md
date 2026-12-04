```python
from itertools import combinations, combinations_with_replacement
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def blue(a,b):
    return (a-b)%8 in (0,1,2,6,7)

def profiles(q):
    if q==16:
        return [((1,)*8,(5,)*8)]
    n=5*q//2
    out=[]
    for h in combinations_with_replacement(range(8),q//2):
        s=tuple(h.count(i) for i in range(8))
        if max(s)==len(h) or s!=min(tuple(s[(a+d*i)%8] for i in range(8))
                                    for a in range(8) for d in (-1,1)):
            continue
        x=tuple(3*q-n-s[i]-s[(i+3)%8]-s[(i+6)%8] for i in range(8))
        w=[i for i in range(8) for _ in range(x[i])]
        if sum(blue(a,b) for a,b in combinations(w,2))<=sum(n-h for h in range(1,q)):
            out.append((s,x))
    return sorted(out,key=lambda z:(sum(a*a for a in z[0]),
        max(abs(8*sum(z[0][(i+j)%8] for j in range(k))-k*sum(z[0]))
            for i in range(8) for k in range(1,8)),z[0]))

def score(w):
    n=len(w)
    L=[[1]*n for _ in w]; R=[[1]*n for _ in w]
    for i in reversed(range(n)):
        for j in range(i+1,n):
            L[i][j]=L[i][j-1]; R[i][j]=R[i+1][j]
            if blue(w[i],w[j]):
                L[i][j]=max(L[i][j],1+R[i+1][j])
                R[i][j]=max(R[i][j],1+L[i][j-1])
    return max(a[-1] for a in L)

def search(q,x,sec):
    n=sum(x); t=q//2
    m=sum(a*(a-1)//2 for a in x)+sum(x[a]*x[b] for a,b in combinations(range(8),2) if blue(a,b))
    D=sum(n-h for h in range(1,q))-m
    pool=IDPool()
    fresh=pool.id
    clauses=[]
    add=clauses.append
    def atmost(v,k):
        if k<0: add([])
        elif k==0: clauses.extend([[-a] for a in v])
        elif k<len(v): clauses.extend(CardEnc.atmost(v,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def either(a,b):
        if a==0: return b
        z=fresh(); add([-a,z]); add([-b,z]); add([a,b,-z]); return z
    A=[a for a in range(8) if x[a]]
    W=[{a:fresh() for a in A} for i in range(n)]
    for row in W:
        add(list(row.values()))
        for a,b in combinations(row.values(),2): add([-a,-b])
    for a in A:
        atmost([row[a] for row in W],x[a])
    if len(set(x))==1:
        add([W[0][0]])
        # Reflect residues so the first non-fixed letter belongs to {1,2,3}.
        for j in range(1,n):
            for a in (5,6,7):
                add([-W[j][a]]+[W[k][b] for k in range(1,j) for b in (1,2,3)])
    neighbor=[]
    for row in W:
        mask={}
        for a in A:
            v=fresh(); mask[a]=v
            for b in A: add([-row[b],v if blue(a,b) else -v])
        neighbor.append(mask)
    E={}
    for i,j in combinations(range(n),2):
        z=fresh(); E[i,j]=z
        for a in A:
            b=neighbor[j][a]
            add([-W[i][a],-z,b]); add([-W[i][a],z,-b])
            b=neighbor[i][a]
            add([-W[j][a],-z,b]); add([-W[j][a],z,-b])

    # The earliest t+1 columns need all their incoming edges, up to loss D.
    # The last t rows analogously need all their outgoing edges. Missing
    # edges here account for distinct unused slots in the global peel bound.
    atmost([-E[i,j] for i,j in combinations(range(t+1),2)]
           +[-E[i,j] for i,j in combinations(range(n-t,n),2)],D)

    prev=E
    used=[]
    for d in range(1,q):
        # After d-1 peels, each previously peeled column-round removed
        # the first possible row; each row-round removed the last possible
        # column. The triangle of potentially surviving cells shrinks.
        lo=d//2
        hi=n-1-(d-1)//2
        nxt={}
        if d%2:
            lines=([(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1))
        else:
            lines=([(i,j) for j in range(hi,i,-1)] for i in range(lo,hi))
        for line in lines:
            earlier=0
            for key in line:
                v=prev[key]
                if earlier:
                    if d==q-1: add([-earlier,-v])
                    else:
                        z=fresh()
                        add([-z,earlier]); add([-z,v]); add([z,-earlier,-v])
                        nxt[key]=z
                earlier=either(earlier,v)
            used.append(earlier)
        prev=nxt
    assert len(used)==m+D
    # One edge is removed per nonempty line. An avoiding order must
    # leave precisely D of the theoretically available lines empty.
    atmost([-v for v in used],D)
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        start=monotonic()
        timer=Timer(sec,sol.interrupt); timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join()
        stats=sol.accum_stats()
        if ans:
            model=set(sol.get_model())
            w=[next(a for a in A if row[a] in model) for row in W]
            v=score(w)
            assert all(w.count(a)==x[a] for a in range(8))
            assert len(w)==(5*q+1)//2 and v<=q
            assert all(blue(a,b) or blue(a,c) or blue(b,c) for a,b,c in combinations(w,3))
            return "HIT",''.join(map(str,w)),v,D
        return "EXCLUDED" if ans is False else "TIMEOUT",D,stats['conflicts'],round(monotonic()-start,3)

jobs=[(6,0,3),(8,0,5),(16,0,40)]
jobs += [(10,i,10) for i in (0,1,2,3,5,6,7,9,13,14,16,18)]
jobs += [(12,i,10) for i in (0,1,2,3,4,5,6,7)]
P={q:profiles(q) for q in (6,8,10,12,16)}
for q,i,budget in jobs:
    s,x=P[q][i]
    r=search(q,x,budget)
    print(q,i,"s="+''.join(map(str,s)),"x="+''.join(map(str,x)),*r,flush=True)
    if r[0]=="HIT": break
```
