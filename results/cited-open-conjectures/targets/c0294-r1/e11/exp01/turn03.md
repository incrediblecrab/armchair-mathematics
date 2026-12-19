```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Check the stronger pair-order statement needed to locate backward arcs, not
# just count them. A backward arc q_j -> p_(i+1) is uncharged if q_(j+1)
# and p_i have different classes. In a nonmergeable pair this forces
# q_(j+1) -> p_i, since the opposite arc would splice the cycles.
def pairtest(p,q,deadline):
    N=p+q
    V=IDPool()
    C=[]
    def add(*xs): C.append(list(xs))
    col=[[V.id(('c',i,k)) for k in range(5)] for i in range(N)]
    for i in range(N):
        add(*col[i])
        for a,b in combinations(col[i],2): add(-a,-b)
    for k in range(5):
        C.extend(CardEnc.atmost([row[k] for row in col],3,vpool=V,
                                encoding=EncType.seqcounter).clauses)
    # Canonical color names in order of first occurrence.
    for i in range(N):
        for k in range(1,5): add(-col[i][k],*(col[j][k-1] for j in range(i)))
    su=list(range(1,p))+[0]+list(range(p+1,N))+[p]
    arc={}
    for i,j in combinations(range(N),2):
        a,b=V.id(('e',i,j)),V.id(('e',j,i))
        arc[i,j],arc[j,i]=a,b
        add(-a,-b)
        for k in range(5):
            add(-col[i][k],-col[j][k],-a)
            add(-col[i][k],-col[j][k],-b)
            add(-col[i][k],col[j][k],a,b)
    for i in range(N): add(arc[i,su[i]])
    A={(i,j):arc[i,su[j]] for i in range(p) for j in range(p,N)}
    B={(i,j):arc[j,su[i]] for i,j in A}
    for key in A: add(-A[key],-B[key])
    for i,k in combinations(range(p),2):
        for j,l in combinations(range(p,N),2):
            add(-B[i,j],-B[k,l],-A[i,l],-A[k,j])
            add(-A[i,j],-A[k,l],-B[i,l],-B[k,j])
    # Normalize an uncharged backward pair by rotating both cycles.
    add(B[0,p]); add(arc[su[p],0])
    opts=[]
    for i,j in A:
        z=V.id(('opt',i,j))
        add(-z,A[i,j]); add(-z,arc[su[i],j])
        opts.append(z)
    add(*opts)
    cuts=0
    with Solver(name='g4',bootstrap_with=C) as sol:
        while monotonic()<deadline and sol.solve():
            model=set(sol.get_model())
            out=[sum(1<<j for j in range(N) if i!=j and arc[i,j] in model)
                 for i in range(N)]
            @lru_cache(None)
            def path(v,rem):
                if not rem: return () if out[v]&1 else None
                cand=out[v]&rem
                while cand:
                    bit=cand&-cand; cand-=bit
                    j=bit.bit_length()-1
                    h=path(j,rem^bit)
                    if h is not None: return (j,)+h
                return None
            h=path(0,(1<<N)-2)
            if h is None:
                return ('stronger lemma FALSE',cuts,
                        tuple(next(k for k in range(5) if col[i][k] in model)
                              for i in range(N)),out)
            h=(0,)+h
            sol.add_clause([-arc[h[i-1],h[i]] for i in range(N)])
            cuts+=1
        return ('timeout' if monotonic()>=deadline else 'UNSAT',cuts)

start=monotonic()
for n in [15,12,11,10,9,8,7,6]:
    for p in range(3,n//2+1):
        if monotonic()-start>200: break
        res=pairtest(p,n-p,min(start+210,monotonic()+15))
        print("pair",p,n-p,res,flush=True)

# If backward arcs are charged, any pair charged to different classes
# forbids a simultaneous occurrence unless an off-diagonal forward splice
# arc is itself backward. Quantify this rule on the new seed end splits.
# At these imbalances the short cycle must have all distinct colors:
# otherwise m drops by >=2, which makes the required imbalance impossible.
from itertools import product
def words(counts):
    n=sum(counts)
    def rec(word):
        if len(word)==n:
            if word[-1]!=word[0]: yield tuple(word)
            return
        for i in range(5):
            if counts[i] and (not word or i!=word[-1]):
                counts[i]-=1
                yield from rec(word+[i])
                counts[i]+=1
    yield from rec([])

for p,q,needs in [(5,10,(9,10)),(4,11,(8,))]:
    P=tuple(range(p))
    cnt=[3-int(i<p) for i in range(5)]
    seen=set()
    num=Counter()
    for Q in words(cnt):
        if Q in seen: continue
        # Rotations of Q and simultaneous rotations of P's color labels.
        for shift in range(p):
            QQ=tuple((a+shift)%p if a<p else a for a in Q)
            for k in range(q): seen.add(QQ[k:]+QQ[:k])
        num['word orbits']+=1
        # Index a backward edge by its actual endpoints (row i,column j).
        loc=[(i,j) for i in range(p) for j in range(q)
             if P[(i-1)%p]==Q[(j+1)%q] and P[i]!=Q[j]]
        for k in needs:
            for bb in combinations(loc,k):
                num[k,'candidate']+=1
                b=set(bb)
                def forward(i,j):
                    return P[i]!=Q[j] and (i,j) not in b
                if any(forward((i-1)%p,(l+1)%q) and
                       forward((h-1)%p,(j+1)%q)
                       for (i,j),(h,l) in combinations(bb,2)
                       if i!=h and j!=l):
                    continue
                num[k,'survives']+=1
                if num[k,'survives']==1: print('first survivor',p,k,Q,bb)
    print("short end",p,q,sorted(num.items(),key=str),flush=True)
```
