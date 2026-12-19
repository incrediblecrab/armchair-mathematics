```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from threading import Timer
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

R = [0x55295ebbc1a0570, 0x55295ebbc1e0570, 0x55295ebbc1e0470,
     0x24c607cfae1c01f0, 0x5aa8aaafc156780]
P = list(combinations(range(12),2))
def side(m):
    return [q for i,q in enumerate(P) if m>>i&1]

# For a 12-side W the complementary 13-set T consists of both pivots
# and eleven others. A row of W misses exactly d_W(w)-4+D_w vertices
# in T, none a pivot. For an edge ab in W, deleting its two rows' union
# of misses from T gives the ENTIRE common red side of ab.
# First check the coverage of the disjoint-side split, before SAT.
for m in R:
    E=side(m)
    d=[sum(a in q for q in E) for a in range(12)]
    hist=Counter()
    for t in range(6):
        for q in combinations_with_replacement(range(12),t):
            miss=[j-4 for j in d]
            for a in q: miss[a]+=1
            if min(miss)<0 or m.bit_count()+6+t<36: continue
            s=min(miss[a]+miss[b] for a,b in E)
            hist[s]+=1
    print("12-side",hex(m),"minimum sum of misses on a red edge:",sorted(hist.items()),flush=True)
    assert max(hist)<=2
# Union zero would give a forbidden 13-side. A union of one gives a
# disjoint 12-side; a union of two gives a disjoint 11-side. If both
# exist, we cover the graph in the first branch.

def verify(base,secs):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(secs,s.interrupt)
        clock.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
        if ans is None: return "UNKNOWN",s.accum_stats()["conflicts"]
        if ans: return "SAT",set(i for i in s.get_model() if i>0)
        proof=s.get_proof()
    with Solver(name="m22",bootstrap_with=base) as check:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            assert not check.propagate(assumptions=[-u for u in q])[0]
            check.add_clause(q)
            n+=1
        assert not check.propagate()[0]
    return "RUP-UNSAT",n

def double12(m,n):
    W,V=range(12),range(12,24)
    p=IDPool()
    E={}
    for j,q in enumerate(P):
        E[q]=bool(m>>j&1)
        E[q[0]+12,q[1]+12]=bool(n>>j&1)
    for q in combinations(range(25),2):
        if q not in E: E[q]=p.id()
    base=[]
    def e(a,b): return E[min(a,b),max(a,b)]
    def neg(u): return not u if type(u) is bool else -u
    def cl(c):
        q=[]
        for u in c:
            if u is True: return
            if u is not False: q.append(u)
        base.append(q)
    def card(L,k,lower):
        L=list(L)
        k-=sum(u is True for u in L)
        q=[u for u in L if type(u) is not bool]
        if (k<=0 if lower else k>=len(q)): return
        if (k>len(q) if lower else k<0): base.append([]); return
        base.extend((CardEnc.atleast if lower else CardEnc.atmost)(q,bound=k,vpool=p).clauses)
    D=[]
    for a in range(25):
        ds=[p.id() for _ in range(5)]
        D.append(ds)
        for u,v in zip(ds,ds[1:]): base.append([-v,u])
        L=ds+[e(a,b) for b in range(25) if a!=b]
        card(L,17,False)
        card(L,17,True)
    L=sum(D,[])
    card(L,5,False)
    card(L,5,True)
    for S,M in ((W,m),(V,n)):
        # e(T)=e(S)+6+D(S) >=36 for the complementary 13-set.
        card([u for a in S for u in D[a]],30-M.bit_count(),True)
    L=[-E[a,b] for a in W for b in V]+D[24]
    k=m.bit_count()+n.bit_count()-49
    card(L,k,False)
    card(L,k,True)
    A=side(m)
    B=[(a+12,b+12) for a,b in side(n)]
    # Any K5 necessarily uses the lone remaining vertex and a red edge
    # of each triangle-free side.
    for a,b in A:
        for c,d in B:
            cl(-e(i,j) for i,j in ((a,c),(a,d),(b,c),(b,d),
                                    (a,24),(b,24),(c,24),(d,24)))
    # In this branch the two original regular pivots lie in V, and the
    # edge of W that exposes V has both endpoints red to every vertex
    # of V. Encode existence, without presuming a rooting of either side.
    for A0,S,reg in ((A,V,False),(B,W,True)):
        choices=[]
        for a,b in A0:
            t=p.id()
            choices.append(t)
            for x in S:
                cl([-t,e(a,x)])
                cl([-t,e(b,x)])
            if reg:
                cl([-t,-D[a][0]])
                cl([-t,-D[b][0]])
                cl([-t,-e(a,24)])
                cl([-t,-e(b,24)])
            else:
                cl([-t,-e(a,24),-e(b,24)])
        cl(choices)
    return base,E

# 24 is precisely the one missed outsider. It is not necessarily blue
# to both regular pivots! Relax those two clauses: T includes X,Y,Z.
# The pivots see all of W in red; no restriction on their ties to 24.
for i in range(5):
    for j in range(5):
        base,E=double12(R[i],R[j])
        B=[(a+12,b+12) for a,b in side(R[j])]
        indicators=base[-1]
        assert len(indicators)==len(B)
        omit={(-t,-E[x,24]) for t,(a,b) in zip(indicators,B) for x in (a,b)}
        base=[c for c in base if tuple(c) not in omit]
        ans,data=verify(base,3)
        if ans=="SAT":
            data=hex(sum(1<<k for k,q in enumerate(combinations(range(25),2))
                         if (E[q] if type(E[q]) is bool else E[q] in data)))
        print("210 disjoint-12 oriented classes",i,j,ans,data,flush=True)
```
