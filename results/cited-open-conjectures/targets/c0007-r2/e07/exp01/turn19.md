```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb
from threading import Timer
from time import monotonic
from hashlib import sha256
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

R = [0x55295ebbc1a0570, 0x55295ebbc1e0570, 0x55295ebbc1e0470,
     0x24c607cfae1c01f0, 0x5aa8aaafc156780]
def f(n):
    return comb(n-4,2) if n>=6 else 0

# Independent root-existence check; even R_ord(K4,AP6)<=20 suffices.
# In a K4-free red graph every red neighbourhood is triangle-free,
# hence has at most 12 vertices. At n=20 the degree cap and density
# force 12-regularity. A 12-neighbourhood U has at most 29 edges.
# Its 8-vertex complement would have at most 120-12*12+29=5 edges.
cap12=max(m.bit_count() for m in R)
assert f(13)>13*5//2 and f(20)==20*12//2
assert f(20)-12*12+cap12<f(8)
print("regular K4 root without the quoted Ramsey value: 20-set forces",
      f(20),"edges; complement of its 12-side has at most",
      f(20)-12*12+cap12,"but needs",f(8),flush=True)

# Independently close the nine weighted 13-sets from the full 38-profile
# degree-18/212 cover. U is the unique 29-edge unordered 12-side.
cases=[
    (0xa00197af2f19c673ce0,(0,5,2,2,0,0,0,0,0,0,0,0,0)),
    (0xa00197af2f19c676ce0,(0,5,0,2,2,0,0,0,0,0,0,0,0)),
    (0xa00197af2f79c670ce0,(0,0,0,5,2,2,0,0,0,0,0,0,0)),
    (0xa00197af3399c670ee4,(5,0,0,2,0,0,0,0,0,0,2,0,0)),
    (0xa00197af3399c670ef0,(5,0,0,0,0,2,0,0,0,0,2,0,0)),
    (0xa00197af3399c670fc4,(5,0,0,2,0,0,0,0,0,0,0,2,0)),
    (0xa00197af3399c670fd0,(5,0,0,0,0,2,0,0,0,0,0,2,0)),
    (0xa00197af3399c673ce0,(0,5,2,2,0,0,0,0,0,0,0,0,0)),
    (0xa00197af3399c675ce0,(0,5,2,0,2,0,0,0,0,0,0,0,0))]
U=range(12); T=range(12,25); V=range(25)
P=list(combinations(V,2))
def unpack(n,m):
    G=nx.Graph(); G.add_nodes_from(range(n))
    G.add_edges_from(q for j,q in enumerate(combinations(range(n),2)) if m>>j&1)
    return G
reps=[unpack(12,m) for m in R]
G,= [g for g in reps if g.number_of_edges()==29]

def make(tm,y):
    H=unpack(13,tm)
    assert 29+tm.bit_count()+156-sum(y)==212
    p=IDPool(); E={}; base=[]
    for a,b in P:
        if b<12: t=G.has_edge(a,b)
        elif a>=12: t=H.has_edge(a-12,b-12)
        elif y[b-12]==0: t=True
        else: t=-p.id()   # positive cross bit = blue
        E[a,b]=t
    def e(a,b): return E[min(a,b),max(a,b)]
    def neg(t): return not t if type(t) is bool else -t
    def cl(c):
        q=[]
        for t in c:
            if t is True:return
            if t is not False:q.append(t)
        base.append(q)
    def card(c,k,lower=False,guard=()):
        if any(t is True for t in guard):return
        c=list(c); k-=sum(t is True for t in c); c=[t for t in c if type(t) is not bool]
        if k<=0 if lower else k>=len(c):return
        if k>len(c) if lower else k<0:cl(guard);return
        if lower and k==1:cl([*guard,*c]);return
        if not lower and not k:
            for t in c:cl([*guard,-t])
            return
        for q in (CardEnc.atleast if lower else CardEnc.atmost)(c,bound=k,vpool=p).clauses:
            cl([*guard,*q])
    ac={}
    def conj(c):
        c=list(c)
        if any(t is False for t in c):return False
        key=tuple(sorted(set(t for t in c if t is not True)))
        if not key:return True
        if len(key)==1:return key[0]
        if key not in ac:
            t=p.id();ac[key]=t
            cl([t,*(-u for u in key)])
            for u in key:cl([-t,u])
        return ac[key]
    for i,k in enumerate(y):
        if k:
            L=[-e(a,12+i) for a in U]
            card(L,k);card(L,k,True)

    # For a red edge of U the common red neighbourhood is wholly
    # inside T. A forbidden induced subset of T must be hit by a
    # missing link from one of the two endpoints. This cut uses the
    # exhaustive 12-side catalogue obtained with the ordered clauses.
    pos=[i for i,k in enumerate(y) if k]
    bad=[]
    for j in range(len(pos)+1):
        for omit in combinations(pos,j):
            S=set(range(13))-set(omit)
            J=H.subgraph(S)
            valid=(len(S)<=12 and not any(nx.triangles(J).values()) and
                   max(dict(J.degree()).values())<=5 and
                   J.number_of_edges()>=f(len(S)))
            if valid and len(S)==12:
                valid=any(nx.is_isomorphic(J,g) for g in reps)
            if valid and len(S)==11:
                valid=J.number_of_edges()<=26
            if not valid:bad.append(frozenset(omit))
    bad=[O for O in bad if not any(O<B for B in bad)]
    for a,b in G.edges:
        for O in bad:
            cl(-e(v,12+j) for j in pos if j not in O for v in (a,b))

    # Every red k-clique has at most 18,12,5,0 common red neighbours
    # for k=1,2,3,4 respectively. Count in both parts, including all
    # T-neighbours present before the link variables are decided.
    for k,cap in enumerate((18,12,5,0),1):
        for S in combinations(V,k):
            edges=[E[q] for q in combinations(S,2)]
            if any(t is False for t in edges):continue
            guard=[neg(t) for t in edges if t is not True]
            J=[conj(e(a,b) for a in S) for b in V if b not in S]
            card(J,cap,guard=guard)
    return p,E,base,bad

def run(base,seconds):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(seconds,s.interrupt);clock.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: clock.cancel();clock.join()
        if ans is None:return "UNKNOWN",s.accum_stats()["conflicts"]
        if ans:return "SAT",set(t for t in s.get_model() if t>0)
        proof=s.get_proof()
    h=sha256();n=0
    with Solver(name="m22",bootstrap_with=base) as ck:
        for ln in proof:
            if ln.startswith("d"):continue
            q=list(map(int,ln.split()));assert q.pop()==0
            assert not ck.propagate(assumptions=[-t for t in q])[0]
            ck.add_clause(q);n+=1;h.update((ln+"\n").encode())
        assert not ck.propagate()[0]
    return "RUP-UNSAT",(n,h.hexdigest()[:16])

# Exact fallback: variables o(a,b) give an arbitrary total order on
# structural labels. A six-vertex violation adds its five consecutive
# order comparisons and its five path-edge literals; these are valid
# clauses for every ordering. Replay any final refutation from scratch.
def ordered(p,E,base,seconds):
    O={q:p.id() for q in P}
    def lt(a,b):return O[a,b] if a<b else -O[b,a]
    for a,b,c in combinations(V,3):
        base.extend([[-O[a,b],-O[b,c],O[a,c]],[O[a,b],O[b,c],-O[a,c]]])
    start=monotonic(); added=0
    with Solver(name="g4",bootstrap_with=base) as s:
        while monotonic()-start<seconds:
            clock=Timer(max(.01,seconds-monotonic()+start),s.interrupt);clock.start()
            try: ans=s.solve_limited(expect_interrupt=True)
            finally:clock.cancel();clock.join()
            if ans is None:return "UNKNOWN-order",added
            if not ans:break
            truth=set(s.get_model())
            order=sorted(V,key=lambda v:sum(lt(w,v) in truth for w in V if w!=v))
            def edge(u,v):return E[min(u,v),max(u,v)]
            def red(u,v):
                t=edge(u,v)
                return t if type(t) is bool else t in truth
            clauses=[]
            for a,b,c,d,e,z in combinations(order,6):
                path=((a,z),(b,z),(b,e),(c,e),(c,d))
                if any(red(u,v) for u,v in path):continue
                S=(a,b,c,d,e,z)
                q=[-lt(u,v) for u,v in zip(S,S[1:])]
                q.extend(edge(u,v) for u,v in path if type(edge(u,v)) is not bool)
                clauses.append(q)
                if len(clauses)>=256:break
            if not clauses:
                mask=sum(1<<i for i,(a,b) in enumerate(combinations(order,2)) if red(a,b))
                assert mask.bit_count()==212
                assert not any(all(red(a,b) for a,b in combinations(S,2)) for S in combinations(order,5))
                return "ORDERED-AVOIDER",hex(mask)
            for q in clauses:s.add_clause(q)
            base.extend(clauses);added+=len(clauses)
        else:return "UNKNOWN-order",added
    return run(base,8)

status=Counter();start=monotonic()
for tm,y in cases:
    if monotonic()-start>250:break
    p,E,base,bad=make(tm,y)
    ans,data=run(base,6)
    if ans=="SAT":
        ans,data=ordered(p,E,base,12)
    status[ans]+=1
    print("degree-18/212",hex(tm),"maximal impossible omission masks",
          sorted(tuple(sorted(t)) for t in bad),ans,data,flush=True)
print("nine-leaf audit",dict(status),"untested",9-sum(status.values()),flush=True)
```
