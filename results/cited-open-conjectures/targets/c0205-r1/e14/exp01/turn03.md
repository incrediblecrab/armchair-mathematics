```python
from pathlib import Path
from tempfile import mkdtemp
src = r'''
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from hashlib import sha256
X=tuple(range(7));Y=tuple(range(7,15));V=X+Y
interfaces={
 "matching":((0,7),(1,8),(2,9),(3,10)),
 "repeated-head":((0,7),(1,7),(2,8),(3,9)),
 "both":((0,7),(0,8),(1,7),(2,9)),
 "repeated-tail":((0,7),(0,8),(1,9),(2,10))}
def card(F,p,vs,k,mode,gate=0):
    vs=list(vs)
    c=getattr(CardEnc,mode)(vs,bound=k,vpool=p,encoding=EncType.seqcounter)
    F.extend(([-gate]+x if gate else x) for x in c.clauses)
def base(name):
    I=interfaces[name];p=IDPool();F=[]
    A={(u,v):p.id() for u in V for v in V if u!=v and (u in Y or v in X or (u,v) in I)}
    F.extend([A[e]] for e in I)
    for i in V:
        card(F,p,[a for (u,v),a in A.items() if u==i],3 if i in X else 4,"equals")
        card(F,p,[a for (u,v),a in A.items() if v==i],3 if i in Y else 4,
             "equals" if i in Y else "atleast")
    # Total heavy count follows from the Y degree totals and the fixed interface.
    # Impose expansion on every X subset and inverse expansion on every Y subset.
    for C,rev in ((X,False),(Y,True)):
        edges=[(v,u) if rev else (u,v) for u,v in I]
        for n in range(1,len(C)+1):
            for U in combinations(C,n):
                others=sorted(set(C)-set(U))
                k=3-len({v for u,v in edges if u in U})
                if k<=0: continue
                if k>len(others): F.append([]);continue
                for T in combinations(others,k-1):
                    F.append([A[(v,u) if rev else (u,v)] for u in U for v in others if v not in T])
    return p,F,A
@lru_cache(None)
def isolated_colors(n):
    return [tuple([0]*a+[1]*b+[2]*(n-a-b)) for a in range(n+1) for b in range(min(2,n-a)+1)]
def orbits(name):
    I=interfaces[name];P=sorted({i for e in I for i in e})
    ux=sorted(set(X)-set(P));uy=sorted(set(Y)-set(P))
    gens=[]
    for perm in permutations(I):
        d=dict(zip(V,V))
        for (u,v),(a,b) in zip(I,perm): d[u]=a;d[v]=b
        if len(set(d.values()))==15 and all((d[u],d[v])==ij for (u,v),ij in zip(I,perm)):
            gens.append([P.index(d[i]) for i in P])
    for c in product(range(3),repeat=len(P)):
        if c.count(1)>2 or any(tuple(c[i] for i in g)<c for g in gens):continue
        d=dict(zip(P,c));left=[(u,v) for u,v in I if d[u]==0];right=[(u,v) for u,v in I if d[v]==2]
        if len(left)+len(right)!=4 or set(left)&set(right):continue
        if len({v for u,v in left})!=len(left) or len({u for u,v in right})!=len(right):continue
        for a in isolated_colors(len(ux)):
            d.update(zip(ux,a));sx=sum(d[i]==1 for i in X)
            if sx+len(left)!=3:continue
            for b in isolated_colors(len(uy)):
                if a.count(1)+b.count(1)+c.count(1)!=2:continue
                d.update(zip(uy,b))
                if not any(d[i]==0 for i in Y) or not any(d[i]==2 for i in X):continue
                yield tuple(d[i] for i in V)
def marginal(name):
    p,F,A=base(name);out=[]
    with Solver(name='g4',bootstrap_with=F) as s:
        for c in orbits(name):
            # One selector per orbit makes the sole-crossing requirement local.
            potential=[(u,v) for u in Y for v in X if c[u]==0 and c[v]==2]
            allowed=[e for e in A if c[e[0]]!=0 or c[e[1]]!=2 or e in potential]
            if any(sum(u==i for u,v in allowed)<(3 if i in X else 4) or
                   sum(v==i for u,v in allowed)<(4 if i in X else 3) for i in V):continue
            t=p.id()
            s.add_clause([-t]+[A[e] for e in potential])
            for e,f in combinations(potential,2):s.add_clause([-t,-A[e],-A[f]])
            bans=[-A[e] for e in A if e not in allowed]
            if s.solve(assumptions=[t]+bans):out.append(c)
            s.add_clause([-t])
    return out
def joint(name):
    p,F,A=base(name);I=interfaces[name]
    H={(u,v):A[u,v] for u in Y for v in X}
    cuts={}
    for (u,v),e in H.items():
        L,R,S=[[p.id() for i in V] for k in range(3)]
        cuts[u,v]=L,R,S
        F.extend(([-e,L[u]],[-e,R[v]]))
        for i in V:
            F.append([-e,L[i],R[i],S[i]])
            for a,b in combinations([L[i],R[i],S[i]],2):F.append([-a,-b])
            for a in (L[i],R[i],S[i]):F.append([-a,e])
        card(F,p,S,2,"atmost");card(F,p,S,2,"atleast",e)
        for (i,j),a in A.items():
            if (i,j)!=(u,v):F.append([-L[i],-R[j],-a])
        def OR(vs):
            z=p.id();F.append([-z]+vs);F.extend([-b,z] for b in vs);return z
        lx=OR([L[i] for i in X]);ry=OR([R[i] for i in Y])
        out=[OR([L[i] for i,j in I if j==b]) for b in sorted({j for i,j in I})]
        inc=[OR([R[j] for i,j in I if i==b]) for b in sorted({i for i,j in I})]
        card(F,p,[S[i] for i in X]+out,3,"atleast",lx)
        card(F,p,[S[i] for i in Y]+inc,3,"atleast",ry)
        for i,j in I:F.append([-lx,-ry,L[i],R[j]])
        for B,C,z in ((L,Y,lx),(R,X,ry)):
            gate=p.id();F.append([-e,z,gate]);card(F,p,[B[i] for i in C],3,"atleast",gate)
    for e,f in combinations(H,2):
        if e[0]==f[0] or e[1]==f[1]:
            side=int(e[0]==f[0])
            F.extend([-cuts[e][side][i],-cuts[f][side][i]] for i in V)
    return p,F,A,H,cuts
def attach(s,p,A,H,cuts,c):
    t=p.id();cross=[e for e in H if c[e[0]]==0 and c[e[1]]==2]
    s.add_clause([-t]+[A[e] for e in cross])
    for e,a in A.items():
        if c[e[0]]==0 and c[e[1]]==2 and e not in H:s.add_clause([-t,-a])
    for e in cross:
        L,R,S=cuts[e]
        for i in V:s.add_clause([-t,-H[e],(L,S,R)[c[i]][i]])
    return t
def check(rows):
    full=32767
    def reach(rs,u,f):
        seen=front=1<<u
        while front:
            b=front&-front;front^=b
            more=rs[b.bit_length()-1]&f&~seen
            front|=more;seen|=more
        return seen
    rev=[sum(1<<u for u in V if rows[u]>>v&1) for v in V]
    bad=set()
    for q in range(3):
        for st in combinations(V,q):
            f=full^sum(1<<i for i in st);u=(f&-f).bit_length()-1
            for rs,back in ((rows,False),(rev,True)):
                l=reach(rs,u,f)
                if l!=f:bad.add((f^l,l) if back else (l,f^l))
    if bad:return sorted(bad),None
    cert={}
    for u in Y:
        for v in X:
            if rows[u]>>v&1:
                dr=rows[:];dr[u]^=1<<v
                for st in combinations(sorted(set(V)-{u,v}),2):
                    if not reach(dr,u,full^sum(1<<i for i in st))>>v&1:
                        cert[u,v]=st;break
    assert len(cert)==12 and all((rows[i].bit_count()==3)!=(rev[i].bit_count()==3) for i in V)
    return [],cert
def run(name,cs,budget,seconds,solver='g4'):
    p,F,A,H,cuts=joint(name);t0=monotonic();done=[];unk=[];extra=set()
    with Solver(name=solver,bootstrap_with=F) as s:
        for idx,c in enumerate(cs):
            if monotonic()-t0>=seconds:break
            tag=attach(s,p,A,H,cuts,c)
            while True:
                s.conf_budget(budget)
                yes=s.solve_limited(assumptions=[tag])
                if yes is None:unk.append(c);break
                if not yes:done.append(c);break
                m=set(s.get_model())
                rows=[sum(1<<j for (i,j),a in A.items() if i==u and a in m) for u in V]
                bad,cert=check(rows)
                if not bad:
                    print("COUNTEREXAMPLE",rows,cert,flush=True)
                    return done,unk,cs[idx+1:]
                for l,r in bad:
                    cl=tuple(a for (i,j),a in A.items() if l>>i&1 and r>>j&1)
                    if cl not in extra:extra.add(cl);s.add_clause(list(cl))
            s.add_clause([-tag])
    remaining=cs[len(done)+len(unk):]
    print(name,"discharged/unknown/unstarted",len(done),len(unk),len(remaining),"connectivity cuts",
          len(extra),"seconds",round(monotonic()-t0,2),flush=True)
    return done,unk,remaining
'''
path=Path(mkdtemp(prefix="mixed15-orbits-"))/"engine.py"
path.write_text(src)
print("engine",path,flush=True)
exec(src)
import json
for name,secs in (("matching",115),("repeated-head",85),("both",10),("repeated-tail",35)):
    cs=marginal(name)
    print(name,"canonical mixed partitions",sum(1 for _ in orbits(name)),
          "pass margin and class expansion",len(cs),"by sx",Counter(sum(c[i]==1 for i in X) for c in cs),flush=True)
    done,unk,rem=run(name,cs,12000,secs)
    path.with_name(name+".json").write_text(json.dumps({"done":done,"unknown":unk,"rest":rem}))
```
