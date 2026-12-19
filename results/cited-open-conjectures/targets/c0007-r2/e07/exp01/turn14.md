```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

live = {
    4: {1:4,2:4,3:1,4:4,5:1,8:4,10:1,13:1,14:1},
    9: {1:4,2:4,3:1,4:4,7:1,8:3,9:1,10:1,12:2},
    15:{1:4,2:4,3:1,4:3,5:1,6:1,8:3,9:1,10:1,12:2}
}
# Exhaust the still-open templates for r=2,3,4,5 separately. r=1
# was excluded for all templates, not just for the chosen root marks.
# Use the triangle-free common side of each pair of roots: internal
# red degree is <=5. An internal edge between regular vertices in
# a side of size n needs d_W(x)+d_W(y)>=n-2. The latter is just the
# proven common-blue cap, applied WITHIN the side.
def instance(i,r):
    seq=tuple(sorted(m for m,n in live[i].items() for _ in range(n)))
    assert len(seq)==21 and all(sum(bool(m&(1<<a)) for m in seq)==7 for a in range(4))
    V=range(25)
    P=list(combinations(V,2))
    pool=IDPool()
    E={}
    for a,b in P:
        if b<4:t=False
        elif a<4:t=bool(seq[b-4]&(1<<a))
        elif seq[a-4]==seq[b-4] and seq[a-4].bit_count()==1:t=True
        else:t=pool.id()
        E[a,b]=t                         # True means BLUE
    def e(a,b): return E[min(a,b),max(a,b)]
    def neg(t): return not t if type(t) is bool else -t
    base=[]
    def cl(c):
        q=[]
        for u in c:
            if u is True:return
            if u is not False:q.append(u)
        base.append(q)
    def card(L,k,lower=False,guard=()):
        if any(u is True for u in guard):return
        L=list(L);k-=sum(u is True for u in L);L=[u for u in L if type(u) is not bool]
        if k<=0 if lower else k>=len(L):return
        if k>len(L) if lower else k<0:cl(guard);return
        if lower and k==1:cl([*guard,*L]);return
        if not lower and k==0:
            for u in L:cl([*guard,-u])
            return
        for c in (CardEnc.atleast if lower else CardEnc.atmost)(L,bound=k,vpool=pool).clauses:
            cl([*guard,*c])
    cached={}
    def both(u,v):
        if u is False or v is False:return False
        if u is True:return v
        if v is True:return u
        key=tuple(sorted((u,v)))
        if key not in cached:
            t=pool.id();cached[key]=t
            base.extend([[-t,u],[-t,v],[t,-u,-v]])
        return cached[key]
    maxD=6-r
    D=[[] if v<4 else [pool.id() for _ in range(maxD)] for v in V]
    I=[ds[0] if ds else False for ds in D]
    card(I,r);card(I,r,True)
    extra=[u for ds in D for u in ds[1:]]
    card(extra,5-r);card(extra,5-r,True)
    for a in V:
        for u,v in zip(D[a],D[a][1:]):cl([-v,u])
        row=[e(a,b) for b in V if a!=b]
        # Red deficit k corresponds exactly to blue degree 7+k.
        for k in range(len(D[a])+1):
            g=([-D[a][k-1]] if k else [])+([D[a][k]] if k<len(D[a]) else [])
            card(row,7+k,False,g)
            card(row,7+k,True,g)
    for m in set(seq):
        grp=[v for v in range(4,25) if seq[v-4]==m]
        for a,b in zip(grp,grp[1:]):
            for u,v in zip(D[a],D[b]):cl([u,-v])
            same=pool.id()
            for k in range(maxD+1):
                cl(([-D[b][k-1]] if k else [])+([D[a][k]] if k<maxD else [])+[same])
            eq=same
            for v in V:
                if v in grp:continue
                u,z=e(a,v),e(b,v)
                if type(u) is bool:assert u is z;continue
                cl([-eq,-u,z]);t=pool.id()
                cl([-eq,u,z,t]);cl([-eq,-u,-z,t]);eq=t
    for a,b in P:
        ab=e(a,b)
        if ab is True:continue
        T=[v for v in V if v not in (a,b)]
        guard=[ab,I[a],I[b]]
        H=[both(e(a,v),e(b,v)) for v in T]
        card(H,2,guard=guard)
        # When h=2, the 11-side must contain an irregular vertex.
        irr=[both(I[v],both(neg(e(a,v)),neg(e(b,v)))) for v in T if v>=4]
        t=pool.id()
        cl([*guard,-t,*irr])
        card(H,1,guard=guard+[t])
        if a<4:
            for k in range(1,len(D[b])+1):
                g=[ab]+([D[b][k]] if k<len(D[b]) else [])
                card(H,3+k,guard=g)
        for z in range(4):
            if z in (a,b) or e(z,a) is not False or e(z,b) is not False:continue
            card((both(neg(e(a,v)),neg(e(b,v))) for v in T if v!=z and e(z,v) is False),
                 5,guard=[ab])
    for a,b in combinations(range(4),2):
        W=[v for v in V if v not in (a,b) and e(a,v) is False and e(b,v) is False]
        n=len(W)
        heavy={}
        for v in W:
            L=[neg(e(v,w)) for w in W if v!=w]
            card(L,5)
            for k in range(max(1,n-7),6):
                t=pool.id();heavy[v,k]=t
                card(L,k,True,[-t])
        for u,v in combinations(W,2):
            for k in range(max(1,n-7),6):
                j=n-2-(k-1)
                if j<max(1,n-7):continue
                cl([e(u,v),I[u],I[v],heavy[u,k]]+([heavy[v,j]] if j<=5 else []))
    def grow(S,cand,k,blue):
        for j,v in enumerate(cand):
            if len(cand)-j<k:break
            if k==1:cl((neg(E[q]) if blue else E[q]) for q in combinations(S+(v,),2))
            else:grow(S+(v,),[w for w in cand[j+1:] if e(v,w) is not (False if blue else True)],k-1,blue)
    grow((),list(V),5,False);grow((),list(V),6,True)
    return base,E

def run(base,secs):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(secs,s.interrupt);clock.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: clock.cancel();clock.join()
        if ans is None:return "UNKNOWN",s.accum_stats()["conflicts"]
        if ans:return "SAT-relax",set(i for i in s.get_model() if i>0)
        pf=s.get_proof()
    with Solver(name="m22",bootstrap_with=base) as ck:
        n=0
        for line in pf:
            if line.startswith("d"):continue
            q=list(map(int,line.split()));assert q.pop()==0
            assert not ck.propagate(assumptions=[-v for v in q])[0]
            ck.add_clause(q);n+=1
        assert not ck.propagate()[0]
    return "RUP-UNSAT",n

start=monotonic()
tested={}
for r in (5,2,3,4):
    for i in (15,9,4):
        if monotonic()-start>248:break
        base,E=instance(i,r)
        ans,data=run(base,12)
        if ans=="SAT-relax":
            data=hex(sum(1<<k for k,t in enumerate(E.values())
                         if not (t if type(t) is bool else t in data)))
        tested[i,r]=ans
        print("210 template, irregular count:",i,r,ans,data,flush=True)
print("leaves still open",[(i,r) for i in live for r in range(2,6)
                            if tested.get((i,r))!="RUP-UNSAT"],flush=True)
```
