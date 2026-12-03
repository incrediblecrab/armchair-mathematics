```python
from itertools import combinations
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Can the full witness target survive even when BOTH cyclic orders are free
# and intervalhood is dropped?  Include all four LL types, not just a matching.
n,k,s=20,4,10
F=(1<<s)-1
ALL=(1<<n)-1
def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def tr(M):
    return [sum(1<<i for i,x in enumerate(M) if x>>j&1) for j in range(len(M))]
pop=np.array([0],np.int8)
for _ in range(n):
    pop=np.r_[pop,pop+1]
def unions(M):
    U=np.zeros(1<<len(M),np.int32)
    for i,x in enumerate(M):
        U[1<<i:2<<i]=U[:1<<i]|x
    return U
def test(t,shape,seconds):
    start=monotonic()
    E=[]; r=c=10
    for a,b in [(3,1),(1,3)]*t+[(2,2)]*(5-2*t):
        E += ([(r+i,c+j) for i in range(a) for j in range(b)] if min(a,b)==1
              else [(r,c),(r+1,c),(r+1,c+1)])
        r+=a; c+=b
    LL=[(i,i) for i in range(4)]+[[(4,4),(0,4),(4,0),(0,1)][shape]]
    fixed=LL+E
    M0=[sum(1<<j for a,j in fixed if a==i) for i in range(n)]
    K0=tr(M0)
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        add=sol.add_clause
        def var(): return pool.id()
        def card(lits,bound,op='atleast',gate=None):
            if op=='atmost' and bound>=len(lits): return
            if op=='atleast' and bound<=0: return
            if bound<0 or bound>len(lits):
                add([] if gate is None else [-gate]); return
            for cl in getattr(CardEnc,op)(lits=lits,bound=bound,vpool=pool,encoding=1).clauses:
                add(cl if gate is None else [-gate]+cl)
        cell={(i,j):var() for i in range(n) for j in range(n) if (i<s)!=(j<s)}
        def line(axis,i):
            return [cell[(j,i) if axis else (i,j)] for j in range(n) if (i<s)!=(j<s)]
        for axis,M in enumerate((M0,K0)):
            for i in range(n):
                card(line(axis,i),5+(i>=s)-M[i].bit_count(),'equals')
        def lex(a,b):
            # Forbid the first unequal bit being (1,0).
            prev=None
            for u,v in zip(a,b):
                prefix=[] if prev is None else [-prev]
                add(prefix+[-u,v])
                nxt=var()
                add(prefix+[u,v,nxt]); add(prefix+[-u,-v,nxt])
                prev=nxt
        for axis,M in enumerate((M0,K0)):
            groups={}
            for i in range(n):
                groups.setdefault((i>=s,M[i]),[]).append(i)
            for group in groups.values():
                for a,b in zip(group,group[1:]): lex(line(axis,a),line(axis,b))
        # Isolated LL components can be permuted as pairs; lex first on
        # low rows. Their columns were NOT ordered by the preceding rule.
        isolated=[a for a,b in LL if M0[a].bit_count()==K0[b].bit_count()==1]
        for a,b in zip(isolated,isolated[1:]): lex(line(0,a),line(0,b))

        regs=[]; domains=[]; pur=[]
        for r,c in E:
            I,J=([var() for _ in range(n)] for _ in range(2))
            regs.append((I,J)); add([I[r]]); add([J[c]])
            card(I+J,17,'equals')
            for i,j in fixed:
                if (i,j)!=(r,c): add([-I[i],-J[j]])
            for (i,j),v in cell.items(): add([-I[i],-J[j],-v])
            pure=[]
            for axis,(P,Q,M,end,other) in enumerate(((I,J,M0,r,c),(J,I,K0,c,r))):
                z=var(); pure.append(z)
                for v in P[:s]: add([-z,-v])
                add([z]+P[:s])
                # A nonempty low subset has |N_high| >= k+|A|-|N_LL(A)|.
                # Introduce one OR per active LL target. This cardinality
                # is valid even when the opposite side has no low vertices.
                T=K0 if not axis else M0
                neigh=[]
                for b in range(s):
                    source=[P[i] for i in ids(T[b])]
                    if not source: continue
                    if len(source)==1: neigh+=source; continue
                    w=var(); neigh.append(w)
                    for v in source: add([-v,w])
                    add([-w]+source)
                # Cancel complementary literals to simplify the counter.
                ls=P[:s]+Q[s:]+[-v for v in neigh]
                cnt=Counter(ls); bound=s-k+len(neigh)
                for v in list(cnt):
                    if v>0:
                        d=min(cnt[v],cnt[-v])
                        cnt[v]-=d; cnt[-v]-=d; bound-=d
                card(list(cnt.elements()),bound,'atmost',gate=-z)

                # If P is pure, opposite high membership is fully determined
                # by its high-row mask, private endpoint and tight expansion.
                options=[]
                for x in range(1,1<<s):
                    if not x>>(end-s)&1: continue
                    a=list(ids(x)); h=0; others=0
                    for i in a:
                        h|=M[i+s]
                        if i+s!=end: others|=M[i+s]
                    if others>>other&1: continue
                    u=len(a); v=h.bit_count(); low=u+k-v
                    if not (u<=low<=s and low>=max(6-M[i+s].bit_count() for i in a)):
                        continue
                    # Removing end loses its private column, leaving a nonempty
                    # tight set. Two private columns there would break expansion.
                    if u<3 or (M[end]&~others).bit_count()!=1: continue
                    # In the opposite low columns, remaining high rows have to
                    # supply the low-column margins not provided by LL edges.
                    B=s-low
                    capacity=sum(min(B,6-M[s+i].bit_count()) for i in range(s) if not x>>i&1)
                    if 5*B>capacity+len(LL): continue
                    o=var(); options.append(o)
                    for i in range(s):
                        add([-o,P[s+i] if x>>i&1 else -P[s+i]])
                        add([-o,Q[s+i] if s+i==other or not h>>(s+i)&1 else -Q[s+i]])
                add([-z]+options)
                domains.append(len(options))
            pur.append(pure)
            for a,b in LL:
                add(pure+[I[a],J[b]])  # every mixed witness covers every LL edge
        card([z for out in pur for z in out],3)
        # Each isolated LL edge has at least three uncovered witnesses.
        for a in isolated:
            b=next(j for i,j in LL if i==a)
            card([v for I,J in regs for v in (I[a],J[b])],12,'atmost')
        for f,e in combinations(range(len(E)),2):
            for axis in (0,1):
                if E[f][1-axis]==E[e][1-axis]:
                    for u,v in zip(regs[f][axis],regs[e][axis]): add([-u,-v])
        cuts=Counter()
        while monotonic()-start<seconds:
            sol.conf_budget(1800)
            ans=sol.solve_limited()
            if ans is None: continue
            if not ans:
                print(t,shape,"UNSAT unrestricted shores",dict(cuts),
                      "pure options",sum(domains),flush=True)
                return
            pos={v for v in sol.get_model() if v>0}
            M=M0[:]
            for (i,j),v in cell.items():
                if v in pos: M[i]|=1<<j
            # Lazy Hall separation in both unequal-degree blocks and exact
            # global row expansion (including all noninterval subsets).
            separated=False
            for lo in (0,s):
                off=s-lo
                U=unions([(M[lo+i]>>off)&F for i in range(s)])
                bad=np.flatnonzero(pop[U]<pop[:1<<s])
                for xx in bad[:32]:
                    x=int(xx)
                    add([cell[lo+i,off+j] for i in ids(x) for j in ids(F^int(U[x]))])
                    cuts['matching']+=1; separated=True
            if separated: continue
            U=unions(M)
            bad=np.flatnonzero((pop>0)&(pop<=n-k)&(pop[U]<pop+k))
            if len(bad):
                for xx in bad[:64]:
                    x=int(xx)
                    add([cell[i,j] for i in ids(x) for j in ids(ALL^int(U[x])) if (i,j) in cell])
                    cuts['expansion']+=1
                continue
            print("FULL unrestricted filling",t,shape,M,
                  [(sum(1<<i for i,x in enumerate(P) if x in pos),
                    sum(1<<i for i,x in enumerate(Q) if x in pos)) for P,Q in regs],
                  flush=True)
            return
        print(t,shape,"budget",dict(cuts),"pure options",sum(domains),flush=True)

for shape in (0,3,1,2):
    for t in (1,2):
        test(t,shape,31)
```
