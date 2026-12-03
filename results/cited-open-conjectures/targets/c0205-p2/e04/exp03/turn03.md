```python
from itertools import combinations, permutations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Glucose4

# Recheck the surviving parameter classes with a different criticality
# encoding. Also test whether connectivity alone is feasible and measure
# how many arcs stay dispensable in the closest directly verified models.
cases = {
    8: [(4,4,1,1,1,6)],
    9: [(4,5,1,1,1,7)],
    10: [(4,6,1,1,1,8),(5,5,1,0,1,8),(5,5,1,1,1,7),
         (5,5,1,1,1,8),(5,5,2,0,2,8),(5,5,2,1,1,8),
         (5,5,2,1,2,7),(5,5,2,2,2,6)]
}

def patterns(r,s,l,a,b):
    pats=set()
    for L in combinations([(i,j) for i in range(s) for j in range(r)],l):
        if len({j for i,j in L if i>=3-a})<a: continue
        if len({i for i,j in L if j>=3-b})<b: continue
        reps=[]
        for order in permutations(L):
            row={}; col={}; code=[]
            for i,j in order:
                x=int(i>=3-a); y=int(j>=3-b)
                if i not in row:
                    row[i]=x*(3-a)+sum((u>=3-a)==bool(x) for u in row)
                if j not in col:
                    col[j]=y*(3-b)+sum((v>=3-b)==bool(y) for v in col)
                code.append((row[i],col[j]))
            reps.append(tuple(sorted(code)))
        pats.add(min(reps))
    return sorted(pats)

def conn(rows,removed):
    n=len(rows); live=set(range(n))-set(removed)
    root=min(live)
    for rev in (False,True):
        seen={root}; todo=[root]
        while todo:
            u=todo.pop()
            new=({v for v in live if u in rows[v]} if rev else rows[u]&live)-seen
            todo.extend(new); seen.update(new)
        if seen!=live: return False
    return True

def verify(m,entries,exits,internal):
    rows=[set(v for v in range(m) if mask>>v&1) for mask in internal]
    assert conn(rows,())
    rows += [set(range(m,m+3))-{m+t} for t in range(3)]
    for t,(e,f) in enumerate(zip(entries,exits)):
        rows[m+t].add(e); rows[f].add(m+t)
    assert all((len(rows[i]),sum(i in row for row in rows))!=(3,3)
               for i in range(m))
    S=[s for k in range(3) for s in combinations(range(m+3),k)]
    assert all(conn(rows,s) for s in S)
    bad=[]
    for i in range(m+3):
        for j in sorted(rows[i]):
            rows[i].remove(j)
            if all(conn(rows,s) for s in S): bad.append((i,j))
            rows[i].add(j)
    assert all(i<m and j<m for i,j in bad)
    return bad

def instance(m,case,L,stats,best,deadline):
    r,s,l,a,b,h=case
    V=range(m); F=set(range(3-a))|set(range(s,s+a))
    E=set(range(3-b))|set(range(r,r+b))
    pool=IDPool(); z=pool.id(); cs=[[z]]
    def add(xs):
        xs=set(xs)
        if z not in xs and not any(-x in xs for x in xs):
            cs.append(list(xs-{-z}))
    def atleast(xs,k):
        k-=xs.count(z); xs=[x for x in xs if abs(x)!=z]
        if k>0:
            if k>len(xs): add([])
            else:
                for t in combinations(xs,len(xs)-k+1): add(t)
    B=[[(z if (i,j) in L else -z) if i<s and j<r else pool.id()
        for j in V] for i in V]
    BT=list(map(list,zip(*B)))
    for A,low,ports in ((B,s,F),(BT,r,E)):
        groups={}
        for i,row in enumerate(A):
            k=4+(i>=low)-(i in ports)
            atleast(row,k)
            if i<low: atleast([-v for v in row],m-k)
            group=(i<low,i in ports,tuple(v==z for v in row))
            if group in groups:
                eq=z
                for u,v in zip(groups[group],row):
                    if u==v: continue
                    add([-eq,u,-v]); nxt=pool.id()
                    add([-eq,-u,-v,nxt]); add([-eq,u,v,nxt]); eq=nxt
            groups[group]=row
        # Exact fan inequalities, including after any two vertex deletions.
        unions=[[-z]*m]; core=sorted(set(V)-ports)
        for mask in range(1,1<<len(core)):
            bit=mask&-mask; i=core[bit.bit_length()-1]; N=[]
            for x,y in zip(unions[mask^bit],A[i]):
                if z in (x,y): N.append(z)
                elif x==-z or x==y: N.append(y)
                elif y==-z: N.append(x)
                else:
                    v=pool.id()
                    add([-v,x,y]); add([v,-x]); add([v,-y]); N.append(v)
            unions.append(N); atleast(N,mask.bit_count()+3)
    HH=[(i,j) for i in range(s,m) for j in range(r,m)]
    cs.extend(CardEnc.equals([B[i][j] for i,j in HH],h,vpool=pool,
                             encoding=EncType.seqcounter).clauses)
    M={(i,j):pool.id() for i in V for j in V if (i<s)!=(j<r)}
    for (i,j),v in M.items(): add([-v,B[i][j]])
    for i in V: add([v for (u,j),v in M.items() if u==i])
    for j in V:
        for x,y in combinations([v for (i,w),v in M.items() if w==j],2):
            add([-x,-y])

    badvars=[]
    for i,j in HH:
        skip=pool.id(); badvars.append(skip)
        R=[pool.id() for _ in V]; C=[pool.id() for _ in V]; side=pool.id()
        add([-B[i][j],skip,R[i]]); add([-B[i][j],skip,C[j]])
        for u in F: add([-side,-R[u]])
        for v in E: add([side,-C[v]])
        cs.extend(CardEnc.atleast(R+C,m-2,vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
        for u in V:
            for v in V:
                if (u,v)!=(i,j): add([-R[u],-C[v],-B[u][v]])
    # No ownership injection or shared-endpoint disjointness is imposed
    # here. Each non-skipped edge needs only its own sole-entry rectangle.
    with ITotalizer(lits=badvars,ubound=h,top_id=pool.top) as tot:
        cs.extend(tot.cnf.clauses)
        with Glucose4(bootstrap_with=cs) as sol:
            def attempt(limit,seconds):
                end=min(deadline,monotonic()+seconds)
                if end<=monotonic(): return None
                sol.clear_interrupt()
                timer=Timer(max(.001,end-monotonic()),sol.interrupt)
                timer.daemon=True; timer.start()
                try:
                    while monotonic()<end:
                        ass=[] if limit==h else [-tot.rhs[limit]]
                        ans=sol.solve_limited(assumptions=ass,expect_interrupt=True)
                        if ans is not True: return ans
                        T={v for v in sol.get_model() if v>0}
                        masks=[sum(1<<j for j in V if B[i][j] in T) for i in V]
                        unions=[0]; ok=True
                        for mask in range(1,(1<<m)-1):
                            bit=mask&-mask
                            N=unions[mask^bit]|masks[bit.bit_length()-1]
                            unions.append(N)
                            if N.bit_count()<=mask.bit_count():
                                sol.add_clause([B[i][j] for i in V if mask>>i&1
                                                for j in V if not (N>>j&1)])
                                ok=False; break
                        if not ok: continue
                        mate=[next(j for j in V if M.get((i,j),0) in T) for i in V]
                        entries=[i for i in V if mate[i] in E]; exits=sorted(F)
                        internal=[sum(1<<j for j in V if i!=j and
                                      masks[i]>>mate[j]&1) for i in V]
                        bad=verify(m,entries,exits,internal)
                        assert len(bad)<=limit
                        if not best or len(bad)<best[0]:
                            best[:]=[len(bad),entries,exits,internal,bad]
                        if not bad:
                            print("LOCAL SOLUTION",m,best,flush=True)
                            raise SystemExit
                        return True
                    return None
                finally:
                    timer.cancel(); timer.join()
            ceiling=h+1; floor=-1
            for label,t,sec in [('free',h,2.0),('zero',0,2.5),('one',1,1.4),
                                ('two',2,1.4),('three',3,1.4)]:
                if t>=ceiling: ans=True
                elif t<=floor: ans=False
                else: ans=attempt(t,sec)
                if ans is True: ceiling=min(ceiling,t)
                elif ans is False: floor=max(floor,t)
                stats[label][str(ans)]+=1

deadline=monotonic()+275
for m,classes in cases.items():
    stats={x:Counter() for x in ('free','zero','one','two','three')}; best=[]
    for c in classes:
        for L in patterns(*c[:5]): instance(m,c,L,stats,best,deadline)
    print("m",m,"feasible by allowed dispensables",
          {k:dict(v) for k,v in stats.items()},
          "best [count,entries,exits,row masks,dispensable arcs]",best,flush=True)
```
