```python
from itertools import combinations as comb, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def setup(gs, ts):
    G=[]; k=0
    for n in map(int,gs):
        G.append(frozenset(range(k,k+n))); k+=n
    T=[frozenset(map(int,t)) for t in ts.split()]
    S=T+[frozenset(e) for e in comb(range(8),2) if not any(set(e)<=s for s in G+T)]
    assert len(S)==12
    return G,S

def cases(G,S):
    aut=[]
    for p in permutations(range(8)):
        if {frozenset(p[k] for k in g) for g in G}!=set(G):continue
        X=[frozenset(p[k] for k in s) for s in S]
        if set(X)==set(S):aut.append((p,[S.index(s) for s in X]))
    raw={(a,b,d) for a,b in comb(range(12),2) if not S[a]&S[b]
         for d in permutations(sorted(G[0]))}
    n=len(raw); out=[]
    while raw:
        i,j,d=min(raw); orbit=set()
        for p,L in aut:
            x,y=sorted((L[i],L[j]))
            f=tuple(p[k] for k in d)
            orbit.update(((x,y,f),(x,y,f[::-1])))
        assert orbit<=raw
        raw-=orbit; out.append((i,j,d,len(orbit)))
    assert sum(c[-1] for c in out)==n
    return out

def clauses(G,S,i,j,d):
    dirs=(8,)+d
    own=[(i,j)]+[(s,) for s in range(12) if s not in (i,j)]
    B=list(range(9,20)); R=sorted(set(range(8))-G[0]); P=R+B
    supp={a:frozenset.union(*(S[s] for s in K)) for a,K in zip(B,own)}
    C=[]; nv=0
    def var():
        nonlocal nv
        nv+=1;return nv
    def equiv(x,a,b):
        pre=[] if x is None else [-x]
        C.extend((pre+[-a,b],pre+[a,-b]))
    lab={}
    for a,b in comb(B,2):
        vs=[]
        for h in sorted(set(range(9))-supp[a]-supp[b]):
            x=lab[a,b,h]=var();vs.append(x)
        C.append(vs);C.extend([-x,-y] for x,y in comb(vs,2))
    for a,b,c in comb(B,3):
        for h in set(range(9))-supp[a]-supp[b]-supp[c]:
            x,y,z=lab[a,b,h],lab[a,c,h],lab[b,c,h]
            C.extend(([-x,-y,z],[-x,-z,y],[-y,-z,x]))
    for h in range(8):
        C.append([x for (a,b,k),x in lab.items() if k==h])
        for a in B:
            C.extend([-x for x in group] for group in comb(
                [lab[a,b,h] for b in B if b>a and (a,b,h) in lab],5))
    yes=var(); C.append([yes])
    F={}; O={}; m=len(dirs)
    for a,b in comb(P,2):
        f=F[a,b]=[-yes]+[var() for _ in range(2*m-1)]+[yes]
        C.extend([-x,y] for x,y in zip(f,f[1:]))
        ini=var(); obs=O[a,b]=[ini]+[var() for _ in f[1:-1]]+[-ini]
        for x,y in zip(f[1:-1],obs[1:-1]):
            C.extend(([x,-ini,y],[x,ini,-y],[-x,-ini,-y],[-x,ini,y]))
        for k,h in enumerate(dirs):
            x,y=f[2*k:2*k+2]
            if a>=9:
                v=lab.get((a,b,h))
                if v:C.extend(([-v,-x],[-v,y],[v,x,-y]))
                else:C.append([x,-y])
            else:
                if b<9:
                    tie=(any({a,b}<=g for g in G) if h==8 else any({a,b,h}<=s for s in S))
                else:tie=h!=8 and any({a,h}<=S[s] for s in own[b-9])
                if tie:C.extend(([-x],[y]))
                else:C.append([x,-y])
    for a,b,c in comb(P,3):
        edges=(a,b),(a,c),(b,c)
        for x,y,z in zip(*(O[e][:-1] for e in edges)):
            C.extend(([-x,-z,y],[x,z,-y]))
        if a>=9:continue
        if b>=9:
            cond=lab.get((b,c,a))
            if cond is None:continue
        elif c>=9:
            if not any({a,b}<=S[s] for s in own[c-9]):continue
            cond=None
        else:
            if not any({a,b,c}<=s for s in S+G):continue
            cond=None
        for x,y,z in zip(*(F[e][1:-1] for e in edges)):
            equiv(cond,x,y);equiv(cond,x,z)
    C.append([O[P[0],P[1]][0]])
    return C

start=monotonic()
spec={1:("5111","056 157 267"),5:("41111","045 146 247 157 067"),
      6:("41111","045 146 356 247 067")}
allcases={}
for k,(gs,ts) in spec.items():
    G,S=setup(gs,ts); reps=cases(G,S)
    allcases[k]=(G,S,reps)
    print("type",k,"order/anchor orbits",len(reps),"labelled cases",sum(a[-1] for a in reps),flush=True)
hist={k:Counter() for k in spec}; weight={k:Counter() for k in spec}
exception={k:[] for k in spec}
for r in range(max(len(reps) for _,_,reps in allcases.values())):
    for k,(G,S,reps) in allcases.items():
        if r>=len(reps):continue
        i,j,d,n=reps[r]
        with Solver(name='cadical195',bootstrap_with=clauses(G,S,i,j,d)) as solver:
            solver.conf_budget(30000)
            result=solver.solve_limited()
            status={True:'SAT',False:'UNSAT',None:'budget'}[result]
        hist[k][status]+=1;weight[k][status]+=n
        if result is not False:exception[k].append((r,i,j,''.join(map(str,d)),status))
    if r%40==39:print("through orbit index",r,{k:dict(v) for k,v in hist.items()},
                         "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>258:break
for k in spec:
    print("type",k,"orbit counts",dict(hist[k]),"labelled counts",dict(weight[k]),
          "untested",len(allcases[k][2])-sum(hist[k].values()),
          "first unresolved",exception[k][:25],flush=True)
```
