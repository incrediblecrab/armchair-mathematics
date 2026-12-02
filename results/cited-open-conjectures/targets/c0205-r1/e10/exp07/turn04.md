```python
import itertools as it
import time, threading, hashlib
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Work before contraction. Low labels 0,1 are the low-low mates, on both
# shores. Test the two surviving square-pair types up to component swap.
sq = []
H = set()
for o in (8,13):
    q = [(o+i,o+j) for i in (0,1) for j in (0,1)]
    sq.append(q)
    H.update(q)
    H.update((o+i,o+j) for i,j in
             ((0,2),(2,2),(2,3),(3,0),(3,4),(4,4)))
fixed = H | {(0,0),(1,1)}
mix = [(i,j) for i in range(18) for j in range(18) if (i<8)!=(j<8)]
pc = np.fromiter((i.bit_count() for i in range(1<<18)), dtype=np.int8)
valid = (pc>=1)&(pc<=15)

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z-=a
def mask(s):
    return sum(1<<i for i in s)
def tr(B):
    return [mask(i for i in range(18) if B[i]>>j&1) for j in range(18)]
def neighborhood(B):
    N=np.zeros(1<<18,dtype=np.int32)
    for i,b in enumerate(B):
        n=1<<i
        np.bitwise_or(N[:n],b,out=N[n:2*n])
    return N

def experiment(pair, components, limit):
    pool=IDPool()
    fresh=pool.id
    F=[]
    def card(v,lo,hi):
        if lo>0:
            F.extend(CardEnc.atleast(v,lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi<len(v):
            F.extend(CardEnc.atmost(v,hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    def either(v):
        x=fresh()
        F.append([-x,*v])
        F.extend([x,-y] for y in v)
        return x
    def both(x,y):
        z=fresh()
        F.extend(([-z,x],[-z,y],[z,-x,-y]))
        return z

    E={e:fresh() for e in mix}
    for (i,j) in fixed:
        E[i,j]=fresh()
        F.append([E[i,j]])
    for side in (0,1):
        for i in range(18):
            v=[E[e] for e in mix if e[side]==i]
            d=(4 if i<8 else 5)-sum(e[side]==i for e in fixed)
            card(v,d,d)
        # Lex order of ordinary low neighborhoods is wlog on both shores.
        for a in range(2,7):
            equal=None
            for b in range(8,18):
                x,y = (E[a,b],E[a+1,b]) if side==0 else (E[b,a],E[b,a+1])
                prefix=[] if equal is None else [-equal]
                F.append([*prefix,-x,y])
                g=fresh()
                F.extend(([g,*prefix,x,y],[g,*prefix,-x,-y]))
                equal=g
    M={e:fresh() for e in mix}
    for e in M:
        F.append([-M[e],E[e]])
    for side in (0,1):
        used={e[side] for e in pair}
        for i in range(18):
            k=int(i not in used)
            card([M[e] for e in mix if e[side]==i],k,k)

    nbr=[[[] for i in range(18)] for d in range(2)]
    for i,j in E:
        nbr[0][i].append(j)
        nbr[1][j].append(i)
    for comp in components:
        o=8+comp*5
        tree=sorted(e for e in H if o<=e[0]<o+5 and e not in pair)
        adj={}
        for i,j in tree:
            adj.setdefault(i,[]).append(18+j)
            adj.setdefault(18+j,[]).append(i)
        assert len(adj)==10 and len(tree)==9
        leaves={v for v in adj if len(adj[v])==1}
        extra=4-len(leaves)
        W={}
        for i,j in tree:
            U=[fresh() for _ in range(18)]
            T=[fresh() for _ in range(18)]
            W[i,j]=(U,T)
            F.extend(([U[i]],[T[j]]))
            # Remove the focal tree edge. The row-side component of size v
            # has v-1 internal edges each with total charge 14. Its total
            # capacity is 13v, so |T|=15-v-(sum of its unused capacities).
            sub={i}
            for _ in range(9):
                sub |= {b for a in sub for b in adj[a] if {a,b}!={i,18+j}}
            hi=15-len(sub)-len(sub&leaves)
            lo=hi-extra
            card(T,lo,hi)
            card(U,16-hi,16-lo)
            card(U+T,16,16)
            for (p,q),x in E.items():
                if (p,q)!=(i,j):
                    F.append([-U[p],-T[q],-x])
            # U minus the focal row has maximum possible neighborhood size
            # |U|+2, and expansion requires it to attain that size. The
            # transpose argument applies to T minus the focal column.
            for d,(A,B,center) in enumerate(((U,T,i),(T,U,j))):
                for b in range(18):
                    vs=[]
                    low=[]
                    for a in nbr[1-d][b]:
                        if a==center:
                            continue
                        e=(a,b) if d==0 else (b,a)
                        z=A[a] if e in fixed else both(A[a],E[e])
                        vs.append(z)
                        if a<8:
                            low.append(z)
                    F.append([B[b],*vs])
                    if b>=8:
                        # If both low subsets are nonempty, expansion of
                        # each is tight: all highs outside the opposite
                        # mask must have a neighbor in its low subset.
                        v=either(low)
                        for al in A[:8]:
                            for bl in B[:8]:
                                F.append([-al,-bl,B[b],v])
        gaps=[]
        for v in sorted(adj):
            row=v<18
            a=v if row else v-18
            incident=[w[1 if row else 0] for e,w in W.items() if e[0 if row else 1]==a]
            local=[]
            for b in range(18):
                z=[w[b] for w in incident]
                for x,y in it.combinations(z,2):
                    F.append([-x,-y])
                e=(a,b) if row else (b,a)
                # A nonneighbor omitted from all incident witnesses uses
                # one capacity unit. There are exactly four per tree.
                if e in fixed:
                    continue
                g=fresh()
                local.append(g)
                F.append([g,*z,*([E[e]] if e in E else [])])
                for x in z:
                    F.append([-g,-x])
                if e in E:
                    F.append([-g,-E[e]])
            if v in leaves:
                F.append(local)
            gaps.extend(local)
        card(gaps,4,4)

    def cut(rows,u,d):
        vals=[]
        for j in range(18):
            a=[(i,j) if d==0 else (j,i) for i in bits(u)]
            if any(e in fixed for e in a):
                vals.append(True)
            else:
                ix=[E[e] for e in a if e in E]
                if ix:
                    vals.append(either(ix))
        forced=sum(x is True for x in vals)
        q=u.bit_count()+3-forced
        vv=[x for x in vals if x is not True]
        if q>len(vv):
            F.append([])
        elif q>0:
            card(vv,q,len(vv))
    # Pure low subsets are cheap, and often tight. It suffices to add
    # their full-shore and large-ordinary-subset cases pre-emptively.
    for u in range(1,256):
        if (u>>2).bit_count()>=5:
            cut(None,u,0)
            cut(None,u,1)
    sha=hashlib.sha256(repr(F).encode()).hexdigest()[:20]
    print("case",pair,components,"vars/clauses",pool.top,len(F),"input",sha,flush=True)
    added=set()
    num=0
    start=time.monotonic()
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        timer=threading.Timer(limit,s.interrupt)
        timer.start()
        try:
            while time.monotonic()-start<limit:
                ans=s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    print("status",ans,"models",num,"expansion cuts",len(added),
                          "conflicts",s.accum_stats()['conflicts'],flush=True)
                    if ans is False:
                        # An incremental proof can use clauses added by the
                        # expansion oracle: all are included in F for replay.
                        proof=s.get_proof() or []
                        with Solver(name='g3',bootstrap_with=F) as checker:
                            cnt=0
                            for line in it.chain(proof,('0',)):
                                if line.startswith('d '):
                                    continue
                                c=list(map(int,line.split()))[:-1]
                                assert not checker.propagate(assumptions=[-x for x in c])[0]
                                checker.add_clause(c)
                                cnt+=1
                        print("RUP verified",cnt,flush=True)
                    return ans
                m=set(s.get_model())
                B=[mask(j for j in range(18) if E.get((i,j),0) in m) for i in range(18)]
                num+=1
                new=[]
                for d,rows in enumerate((B,tr(B))):
                    N=neighborhood(rows)
                    fail=np.flatnonzero(valid & (pc[N]-pc<3))
                    if len(fail):
                        for u in sorted(map(int,fail),key=lambda x:(x.bit_count(),x))[:16]:
                            assert (d,u) not in added
                            new.append((d,u))
                if not new:
                    match=sorted(set(pair)|{e for e,x in M.items() if x in m})
                    print("expanding B; M",B,[j for i,j in match],flush=True)
                    # Mark every edge using all tight sets, independent of SAT.
                    C=tr(B)
                    marked=[0]*18
                    N=neighborhood(B)
                    for u0 in np.flatnonzero(valid & (pc[N]-pc==3)):
                        u=int(u0)
                        for j in bits(int(N[u])):
                            a=u&C[j]
                            if a.bit_count()==1:
                                marked[a.bit_length()-1]|=1<<j
                    miss=[(i,j) for i,r in enumerate(B) for j in bits(r&~marked[i])
                          if (i,j) not in match]
                    print("nonmatching unmarked",miss,flush=True)
                    if not miss:
                        J=dict(match)
                        inv={j:i for i,j in match}
                        A=[mask(inv[j] for j in bits(r) if j!=J[i]) for i,r in enumerate(B)]
                        full=(1<<18)-1
                        dels=[mask(c) for h in range(3) for c in it.combinations(range(18),h)]
                        def reach(i,s):
                            z=1<<i
                            while True:
                                t=z
                                for x in bits(z):
                                    t|=A[x]
                                t&=~s
                                if t==z:
                                    return z
                                z=t
                        assert all(reach(i,s)==full^s for s in dels for i in bits(full^s))
                        assert not any(a.bit_count()==b.bit_count()==3 for a,b in zip(A,tr(A)))
                        cert=[]
                        for i,j in [(i,j) for i,r in enumerate(A) for j in bits(r)]:
                            A[i]^=1<<j
                            s=next(s for s in dels if not s&((1<<i)|(1<<j)) and not reach(i,s)>>j&1)
                            u=reach(i,s)
                            assert mask(inv[b] for b in range(18) if any(
                                B[x]>>b&1 and (x,b)!=(i,J[j]) for x in bits(u))) & ~u == s
                            cert.append((i,j,u,s))
                            A[i]^=1<<j
                        print("COUNTEREXAMPLE 172 deletion sets, rows, certificates",A,cert,flush=True)
                    return True
                prev=len(F)
                for d,u in new:
                    added.add((d,u))
                    cut(None,u,d)
                s.append_formula(F[prev:])
        finally:
            timer.cancel()
            timer.join()
    print("time budget reached",flush=True)

for pair in [((8,9),(14,13)),((8,8),(13,13))]:
    ans=experiment(pair,[0],38)
    if ans is not False:
        experiment(pair,[0,1],62)
```
