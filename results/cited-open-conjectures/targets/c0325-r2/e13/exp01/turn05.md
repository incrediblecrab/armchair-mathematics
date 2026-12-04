```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Ordered profile pairs surviving the preceding two named-color tests.
rows = {
7: """
211111/53 2221/4333 2221/44 52/
22111/4333 22111/53 2221/4333 2221/44 511/3 52/
22111/44 22111/53 2221/4333 2221/44 511/3 52/
22111/5 22111/53 2221/4333 2221/44 511/3 52/
22111/53 22111/4333 22111/44 22111/5 22111/53 2221/433 2221/4333 2221/44 31111/5 3211/33333 3211/433 322/3333 421/33 511/3 52/
2221/33333 511/3
2221/433 22111/53 511/3
2221/4333 211111/53 22111/4333 22111/44 22111/5 22111/53 2221/4333 2221/44 31111/5 3211/33333 3211/433 4111/333 4111/4 511/3 52/
2221/44 211111/53 22111/4333 22111/44 22111/5 22111/53 2221/4333 2221/44 31111/5 3211/33333 3211/433 4111/333 4111/4 511/3 52/
31111/5 22111/53 2221/4333 2221/44 322/3333 511/3 52/
3211/33333 22111/53 2221/4333 2221/44 3211/33333 3211/433 511/3 52/
3211/433 22111/53 2221/4333 2221/44 3211/33333 3211/433 511/3 52/
322/3333 22111/53 31111/5 511/3
331/333 511/3
4111/333 2221/4333 2221/44 52/
4111/4 2221/4333 2221/44 52/
421/33 22111/53 511/3
511/3 22111/4333 22111/44 22111/5 22111/53 2221/33333 2221/433 2221/4333 2221/44 31111/5 3211/33333 3211/433 322/3333 331/333 421/33 511/3 52/
52/ 211111/53 22111/4333 22111/44 22111/5 22111/53 2221/4333 2221/44 31111/5 3211/33333 3211/433 4111/333 4111/4 511/3 52/
""",
8: """
211111/53 221111/63 2222/4433
22111/4333 221111/63 22211/44333 22211/5333 22211/54 3221/4433
22111/44 221111/63 22211/44333 22211/5333 22211/54 3221/4433
22111/5 221111/63 22211/44333 22211/5333 22211/54
22111/53 221111/63 22211/4433 22211/44333 22211/533 22211/5333 22211/54 2222/4433 311111/6 32111/433333 32111/533 3221/43333 521/33
2221/43 221111/63
2221/433 221111/63 311111/6
2221/44 221111/4333333 221111/44333 221111/5333 221111/54 221111/63 22211/44333 22211/5333 22211/54 311111/6 32111/433333 32111/4433 32111/533 3221/4433 3311/43333 5111/333 5111/4
31111/5 221111/63 22211/44333 22211/5333 22211/54 2222/4433
3211/3333 221111/63
3211/43 221111/63
3211/433 221111/63 22211/44333 22211/5333 22211/54 311111/6 3221/4433 3311/43333
322/333 221111/63
322/3333 221111/63 311111/6
4111/333 221111/63 3221/4433
4111/4 221111/63 3221/4433
421/33 221111/63
511/ 221111/63 22211/44333 22211/5333 22211/54 3221/4433
511/3 221111/63 22211/33333333 22211/433333 22211/4433 22211/44333 22211/533 22211/5333 22211/54 2222/4433 311111/6 32111/433333 32111/4433 32111/533 3221/43333 3221/443 3221/4433 3311/43333 521/33
52/ 221111/4333333 221111/44333 221111/5333 221111/54 221111/63 22211/44333 22211/5333 22211/54 311111/6 32111/433333 32111/4433 32111/533 3221/4433 3311/43333 5111/333 5111/4
""",
9: """
31111/5 22221/54333 22221/55
511/3 222111/4443333 222111/6333 222111/64 22221/5333333 22221/54333 22221/55 32211/4433333 32211/44433 32211/533333 32211/5433
52/ 222111/4443333 222111/6333 222111/64 321111/444333 321111/633
"""}

def bits(mask):
    while mask:
        u=mask&-mask
        yield u.bit_length()-1
        mask-=u

@lru_cache(None)
def action(d):
    groups=[]; t=0
    for s in d:
        groups.append(tuple(range(t,t+s))); t+=s
    maps=[]
    def extend(i,used,p):
        if i==len(groups):
            v=[0]*(1<<t)
            for x in range(1,len(v)):
                u=x&-x; v[x]=v[x-u]|(1<<p[u.bit_length()-1])
            maps.append(tuple(v))
            return
        for j,g in enumerate(groups):
            if j not in used and len(g)==d[i]:
                for q in permutations(g): extend(i+1,used|{j},p+q)
    extend(0,set(),())
    return tuple(sum(1<<i for i in g) for g in groups),maps

@lru_cache(None)
def skeletons(name,m):
    left,right=name.split("/")
    d=tuple(map(int,left)); ks=tuple(map(int,right)); n=sum(d)
    dirs,G=action(d)
    states=[()]
    for k in ks:
        pool=[sum(1<<i for i in q) for q in combinations(range(n),k)]
        pool=[u for u in pool if all((u&v).bit_count()<=1 for v in dirs)]
        seen=set(); new=[]
        for es in states:
            for u in pool:
                if any((u&v).bit_count()>1 for v in es): continue
                q=tuple(sorted(es+(u,)))
                if q in seen: continue
                new.append(q)
                seen.update(tuple(sorted(g[v] for v in q)) for g in G)
        states=new
    result=[]
    for es in states:
        doubles=[(1<<i)|(1<<j) for i,j in combinations(range(n),2)
                 if not any((v>>i&1) and (v>>j&1) for v in dirs+es)]
        edges=tuple(sorted(es+tuple(doubles),key=lambda v:(-v.bit_count(),v)))
        cap=tuple(m-sum(v>>i&1 for v in edges) for i in range(n))
        if min(cap)<2: continue
        autos=[g for g in G if tuple(sorted(g[v] for v in es))==es]
        result.append((dirs,edges,cap,autos))
    return result

def diagram_solver(R,B):
    dr,E,cr,gr=R; db,F,cb,gb=B
    a,b=len(cr),len(cb)
    cells=[[1+i*b+j for j in range(b)] for i in range(a)]
    nv=a*b; clauses=[]
    def assign(edges,cap,cross):
        nonlocal nv
        V=[]
        for e in edges:
            vs=[]
            for j,c in enumerate(cap):
                nv+=1; vs.append(nv)
                if e.bit_count()>c: clauses.append([-nv])
                for i in bits(e): clauses.append([-nv,cross[i][j]])
            clauses.append(vs)
            clauses.extend([-x,-y] for x,y in combinations(vs,2))
            V.append(vs)
        for j,c in enumerate(cap):
            col=[v[j] for v in V]
            clauses.append(col)
            for x,y in combinations(range(len(edges)),2):
                if edges[x]&edges[y]: clauses.append([-col[x],-col[y]])
            def over(pos,mask,sel):
                for i in range(pos,len(edges)):
                    e=edges[i]
                    if e&mask: continue
                    u=e|mask; pick=sel+[-col[i]]
                    if u.bit_count()>c:
                        clauses.append(pick)
                    else: over(i+1,u,pick)
            over(0,0,[])
        return V
    A=assign(E,cb,cells)
    Bv=assign(F,cr,[[-cells[i][j] for i in range(a)] for j in range(b)])
    # Independently fix the witness of E[0] up to blue automorphisms,
    # then that of F[0] up to red automorphisms stabilizing E[0].
    for v,G,n in ((A[0],gb,b),(Bv[0],[g for g in gr if g[E[0]]==E[0]],a)):
        reps=[j for j in range(n) if min(g[1<<j] for g in G)==1<<j]
        clauses.append([v[j] for j in reps])
    return Solver(name="cadical195",bootstrap_with=clauses),A,Bv

@lru_cache(None)
def masktable(n):
    M=np.arange(1<<n)
    pop=np.array([i.bit_count() for i in range(1<<n)],dtype=np.int16)
    return pop[M[:,None]&M[None,:]],pop

def melchior(R,B,wr,wb):
    dr,E,cr,_=R; db,F,cb,_=B
    a,b=len(cr),len(cb); h=1<<(a+b)
    vertices=[u|h for u in dr]+[(v<<a)|h for v in db]
    vertices += [u|(1<<(a+j)) for u,j in zip(E,wr)]
    vertices += [(v<<a)|(1<<i) for v,i in zip(F,wb)]
    for i,j in product(range(a),range(b)):
        if not any((v>>i&1) and (v>>(a+j)&1) for v in vertices):
            vertices.append((1<<i)|(1<<(a+j)))
    assert sum(comb(v.bit_count(),2) for v in vertices)==comb(a+b+1,2)
    U,pr=masktable(a); V,pb=masktable(b)
    size=pr[:,None]+pb[None,:]
    worst=0; witness=None
    for keep in (0,1):
        N=size+keep
        slack=np.where(N>=2,-3,0).astype(np.int16)
        for v in vertices:
            k=U[v% (1<<a)][:,None]+V[(v>>a)% (1<<b)][None,:]+keep*bool(v&h)
            slack+=np.where(k>=2,3-k+N*(k==N),0)
        val=int(slack.min())
        if val<worst:
            worst=val
            x,y=np.unravel_index(slack.argmin(),slack.shape)
            witness=(int(x),int(y),keep)
    return worst,witness

start=monotonic()
for b in (7,8,9):
    ps=[(l.split()[0],s) for l in rows[b].strip().splitlines() for s in l.split()[1:]]
    assert len(set(ps))=={7:125,8:108,9:17}[b]
    if b==7:
        assert set(ps)=={(s,r) for r,s in ps}
        ps=[(r,s) for r,s in ps if r<=s]
    totals=Counter(); satprofiles=[]; deficits=Counter(); first=None
    for r,s in sorted(ps):
        sat=0
        for i,R in enumerate(skeletons(r,b)):
            for j,B in enumerate(skeletons(s,7)):
                if b==7 and r==s and i>j: continue
                totals["skeleton pairs"]+=1
                solver,A,D=diagram_solver(R,B)
                with solver:
                    if not solver.solve(): continue
                    model=set(solver.get_model())
                wr=tuple(next(k for k,x in enumerate(v) if x in model) for v in A)
                wb=tuple(next(k for k,x in enumerate(v) if x in model) for v in D)
                sat+=1
                deficit,sub=melchior(R,B,wr,wb); deficits[deficit]+=1
                if deficit==0 and first is None:
                    first=(r,s,R[:2],B[:2],wr,wb)
        if sat: satprofiles.append((r,s,sat))
        totals["SAT skeleton pairs"]+=sat
    print("b",b,"profile pairs up to color exchange where applicable",len(ps),
          "totals",dict(totals),"SAT profile pairs",len(satprofiles),
          "all-subset worst slack for FIRST model only",sorted(deficits.items()),
          "elapsed",round(monotonic()-start,1),flush=True)
    print("SAT profile pairs with skeleton counts",satprofiles,flush=True)
    if first: print("first full-Melchior model (profiles, skeletons, witnesses)",first,flush=True)
```
