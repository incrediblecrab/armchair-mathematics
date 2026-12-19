```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

bits=(1,2,4,8)
maps=[tuple(sum(p[i] for i in range(4) if m>>i&1) for m in range(16)) for p in permutations(bits)]
orbit=set()
for t in (5,6,7):
    for D in combinations_with_replacement([m for m in range(1,16) if m.bit_count()>1],t):
        if sum(m.bit_count()-1 for m in D)!=7:continue
        ss=tuple(7-sum(bool(m&b) for m in D) for b in bits)
        if min(ss)<0 or max(ss)>4 or sum(ss)+t!=21:continue
        seq=D+tuple(b for b,k in zip(bits,ss) for _ in range(k))
        orbit.add((tuple(sorted(ss,reverse=True)),min(tuple(sorted(p[m] for m in seq)) for p in maps)))
Ts=sorted(orbit,key=lambda a:(tuple(-k for k in a[0]),a[1]))
live=[i for i,(_,s) in enumerate(Ts) if max(sum(m&(a|b)==(a|b) for m in s)
      for a,b in combinations(bits,2))<=2]
print("cap-two live templates",live,flush=True)

# Work in BLUE variables. A red edge between regular vertices has at most
# two common blues, by the 12+12 and 12+11 exclusions. Its common red side
# has size 9+h; at h=2 the side must contain an irregular vertex (turn 11).
# Also, three vertices seeing a common blue triple cannot include a
# regular red pair. Impose this directly for all known blue triples.
def instance(seq):
    p=IDPool()
    V=range(25)
    P=list(combinations(V,2))
    E={}
    for a,b in P:
        if b<4:t=False
        elif a<4:t=bool(seq[b-4]&(1<<a))
        elif seq[a-4]==seq[b-4] and seq[a-4].bit_count()==1:t=True
        else:t=p.id()
        E[a,b]=t
    def e(a,b): return E[min(a,b),max(a,b)]
    def neg(t): return not t if type(t) is bool else -t
    cnf=[]
    def cl(c):
        q=[]
        for t in c:
            if t is True:return
            if t is not False:q.append(t)
        cnf.append(q)
    def card(L,k,lower=False,guard=(),dual=False):
        if any(t is True for t in guard):return
        L=list(L);k-=sum(t is True for t in L);L=[t for t in L if type(t) is not bool]
        if k<=0 if lower else k>=len(L):return
        if k>len(L) if lower else k<0:cl(guard);return
        if dual: L=[-u for u in L];k=len(L)-k;lower=not lower
        if not lower and k==0:
            for t in L:cl([*guard,-t])
        elif lower and k==1:cl([*guard,*L])
        else:
            for c in (CardEnc.atleast if lower else CardEnc.atmost)(L,bound=k,vpool=p).clauses:cl([*guard,*c])
    joint={}
    def both(u,v):
        if u is False or v is False:return False
        if u is True:return v
        if v is True:return u
        key=tuple(sorted((u,v)))
        if key in joint:return joint[key]
        t=p.id();joint[key]=t
        cnf.extend([[-t,u],[-t,v],[t,-u,-v]])
        return t
    D=[[] if v<4 else [p.id() for _ in range(4)] for v in V] # r=1 was excluded
    I=[ds[0] if ds else False for ds in D]
    for v in V:
        for a,b in zip(D[v],D[v][1:]):cl([-b,a])
        row=[e(v,w) for w in V if w!=v]
        for k in range(len(D[v])+1):
            guard=([-D[v][k-1]] if k else [])+([D[v][k]] if k<len(D[v]) else [])
            card(row,7+k,False,guard)
            card(row,7+k,True,guard,True)
    ds=sum(D,[])
    card(ds,5);card(ds,5,True,dual=True)
    card(I,2,True)
    for m in set(seq):
        grp=[v for v in range(4,25) if seq[v-4]==m]
        for a,b in zip(grp,grp[1:]):
            # Sort by decreasing deficit, then increasing inter-class row.
            for u,v in zip(D[a],D[b]):cl([u,-v])
            same=p.id()
            for k in range(5):
                guard=([-D[b][k-1]] if k else [])+([D[a][k]] if k<4 else [])
                cl(guard+[same])
            eq=same
            for v in V:
                if v in grp:continue
                u,z=e(a,v),e(b,v)
                if type(u) is bool:assert u is z;continue
                cl([-eq,-u,z]);t=p.id()
                cl([-eq,u,z,t]);cl([-eq,-u,-z,t]);eq=t
    for a,b in P:
        ab=e(a,b)
        if ab is True:continue
        guard=[ab,I[a],I[b]]
        others=[v for v in V if v not in (a,b)]
        h=[both(e(a,v),e(b,v)) for v in others]
        card(h,2,guard=guard)
        # Even for irregular pairs the common red side has at most 12
        # vertices. If h=2 on a regular pair, there is an irregular
        # common red neighbour. Encode the implication with a selector.
        irregular=[both(I[v],both(neg(e(a,v)),neg(e(b,v)))) for v in others if v>=4]
        t=p.id()
        cl([*guard,-t,*irregular])
        card(h,1,guard=guard+[t])
        if a<4:
            for k in range(1,5):
                g=[ab]+([D[b][k]] if k<len(D[b]) else [])
                card(h,3+k,guard=g)
        # For every fixed root that forms a red triangle with a,b,
        # common red degree <=5; count in that root's fixed red neighbourhood.
        for z in range(4):
            if z in (a,b) or e(z,a) is not False or e(z,b) is not False:continue
            card((both(neg(e(a,v)),neg(e(b,v))) for v in others if v!=z and e(z,v) is False),
                 5,guard=[ab])
    def grow(S,cand,k,blue):
        for j,v in enumerate(cand):
            if len(cand)-j<k:break
            if k==1:cl((neg(E[q]) if blue else E[q]) for q in combinations(S+(v,),2))
            else:grow(S+(v,),[w for w in cand[j+1:] if e(v,w) is not (False if blue else True)],k-1,blue)
    grow((),list(V),5,False);grow((),list(V),6,True)
    return cnf,E,I,p,card

def certify(base,secs):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(secs,s.interrupt);clock.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:clock.cancel();clock.join()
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
for i in [2,17,4,7,8,9,3,11,15,14]:
    if monotonic()-start>245:break
    base,E,I,p,card=instance(Ts[i][1])
    ans,data=certify(base,9 if i in (2,17) else 5)
    if ans=="SAT-relax":
        data=(sum(t in data for t in I if type(t) is not bool),
             hex(sum(1<<k for k,t in enumerate(E.values()) if not(t if type(t) is bool else t in data))))
    print("210 template",i,"r=2..5",ans,data,flush=True)
```
