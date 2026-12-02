```python
from pathlib import Path
from tempfile import mkdtemp
src = r'''
from itertools import combinations, permutations
from collections import defaultdict
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

X, Y, V = tuple(range(7)), tuple(range(7,15)), tuple(range(15))
interfaces = {
    "matching": ((0,7),(1,8),(2,9),(3,10)),
    "repeated-head": ((0,7),(1,7),(2,8),(3,9)),
    "both": ((0,7),(0,8),(1,7),(2,9)),
    "repeated-tail": ((0,7),(0,8),(1,9),(2,10)),
}
def build(name):
    I = interfaces[name]
    pool = IDPool()
    var = pool.id
    F = []
    def card(vs,k,mode,gate=None):
        vs = list(vs)
        cnf = getattr(CardEnc,mode)(vs,bound=k,vpool=pool,encoding=EncType.seqcounter)
        F.extend(([-gate]+c if gate is not None else c) for c in cnf.clauses)
    def OR(vs):
        v = var()
        F.append([-v,*vs])
        F.extend([v,-w] for w in vs)
        return v
    A = {(i,j):var() for i in V for j in V if i!=j and
         (i not in X or j not in Y or (i,j) in I)}
    F.extend([A[p]] for p in I)
    H = {(i,j):A[i,j] for i in Y for j in X}
    # With h=12, the Y outdegrees sum to 32. The X indegrees sum to 29.
    for i in V:
        card((v for (u,w),v in A.items() if u==i),3 if i in X else 4,"equals")
        inc = [v for (u,w),v in A.items() if w==i]
        card(inc,3 if i in Y else 4,"equals" if i in Y else "atleast")
    card(H.values(),12,"equals")

    cuts = {}
    for (u,v),e in H.items():
        L,R,S = [[var() for _ in V] for side in range(3)]
        cuts[u,v] = L,R,S
        F.extend(([-e,L[u]],[-e,R[v]]))
        for i in V:
            F.append([-e,L[i],R[i],S[i]])
            for a,b in combinations([L[i],R[i],S[i]],2): F.append([-a,-b])
            for w in (L[i],R[i],S[i]): F.append([-w,e])
        card(S,2,"atmost")
        card(S,2,"atleast",e)
        for (i,j),a in A.items():
            if (i,j)!=(u,v): F.append([-L[i],-R[j],-a])
        lx = OR([L[i] for i in X])
        ry = OR([R[i] for i in Y])
        # Distinct external neighbors required by strong 3-connectivity.
        outmarks = [OR([L[i] for i,j in I if j==b]) for b in sorted({j for i,j in I})]
        inmarks = [OR([R[j] for i,j in I if i==b]) for b in sorted({i for i,j in I})]
        card([S[i] for i in X]+outmarks,3,"atleast",lx)
        card([S[i] for i in Y]+inmarks,3,"atleast",ry)
        for i,j in I: F.append([-lx,-ry,L[i],R[j]])
        # In a pure L every vertex has outdegree four. Even with the
        # sole crossing, one or two such vertices cannot form L. Dual for R.
        for arr,cls,nonpure in ((L,Y,lx),(R,X,ry)):
            gate = var()
            F.append([-e,nonpure,gate])
            card([arr[i] for i in cls],3,"atleast",gate)
    for (u,v),(w,b) in combinations(H,2):
        if u==w or v==b:
            side = int(u==w)
            F.extend([-cuts[u,v][side][i],-cuts[w,b][side][i]] for i in V)

    # Symmetries: interface edge permutations and transpositions of unused vertices.
    gens = []
    for p in permutations(I):
        d = dict(zip(V,V))
        for (i,j),(a,b) in zip(I,p): d[i],d[j]=a,b
        if len(set(d.values()))==15 and all((d[i],d[j])==ij for (i,j),ij in zip(I,p)):
            gens.append(tuple(d.values()))
    unused = [set(X)-{i for i,j in I},set(Y)-{j for i,j in I}]
    for U in unused:
        for i,j in combinations(sorted(U),2):
            d=list(V); d[i],d[j]=j,i; gens.append(tuple(d))
    reps, unseen = [],set(H)
    while unseen:
        p = min(unseen); reps.append(p)
        orb={p}
        while True:
            new=orb|{(g[i],g[j]) for g in gens for i,j in orb}
            if new==orb: break
            orb=new
        unseen-=orb
    tags={}
    for u,v in reps:
        L,R,S=cuts[u,v]; t=tags[u,v]=var()
        F.extend(([-t,H[u,v]],[-t,*[L[i] for i in X]],[-t,*[R[i] for i in Y]]))
        # Lex-leader on the planted partition only, within the stabilizer.
        for g in gens:
            if g[u]!=u or g[v]!=v: continue
            pairs=[(B[i],B[g[i]]) for i in V if i!=g[i] for B in (L,R)]
            prefix=t
            for z,(a,b) in enumerate(pairs):
                F.append([-prefix,-a,b])
                if z+1<len(pairs):
                    nxt=var()
                    F.extend(([-prefix,a,b,nxt],[-prefix,-a,-b,nxt]))
                    prefix=nxt
    F.append(list(tags.values()))
    return F,A,H,cuts,tags

def check(rows):
    full=(1<<15)-1
    def reach(rs,u,f):
        seen=front=1<<u
        while front:
            b=front&-front
            front^=b
            more=rs[b.bit_length()-1]&f&~seen
            front|=more; seen|=more
        return seen
    def reverse(rs):
        return [sum(1<<u for u in V if rs[u]>>v&1) for v in V]
    rev=reverse(rows)
    bad=[]
    for q in range(3):
        for s in combinations(V,q):
            f=full^sum(1<<i for i in s)
            root=(f&-f).bit_length()-1
            for rs,back in ((rows,False),(rev,True)):
                l=reach(rs,root,f)
                if l!=f:
                    bad.append((f^l,l) if back else (l,f^l))
    if bad: return bad,None
    cert={}
    for u in Y:
        for v in X:
            if not rows[u]>>v&1: continue
            dr=rows[:]; dr[u]^=1<<v
            for s in combinations(set(V)-{u,v},2):
                if not reach(dr,u,full^sum(1<<i for i in s))>>v&1:
                    cert[u,v]=s; break
    return [],cert

def solve(name,seconds,solver='g4'):
    t0=monotonic()
    F,A,H,cuts,tags=build(name)
    print(name,"CNF",len(F),"pivot orbits",list(tags),flush=True)
    with Solver(name=solver,bootstrap_with=F,with_proof=True) as ss:
        timer=Timer(seconds,ss.interrupt);timer.start()
        extra=set()
        try:
            while True:
                result=ss.solve_limited(expect_interrupt=True)
                if result is None: print("UNKNOWN",name,len(extra),ss.accum_stats(),flush=True);return
                if not result:
                    proof=ss.get_proof() or []
                    print("UNSAT",name,"connectivity cuts",len(extra),"proof lines",len(proof),
                          "sha256",sha256('\n'.join(proof).encode()).hexdigest(),
                          "seconds",round(monotonic()-t0,2),flush=True)
                    return
                model=set(ss.get_model())
                rows=[sum(1<<j for (i,j),a in A.items() if i==u and a in model) for u in V]
                bad,cert=check(rows)
                if not bad:
                    assert len(cert)==12 and all((rows[i].bit_count()==3) !=
                          (sum(r>>i&1 for r in rows)==3) for i in V)
                    print("COUNTEREXAMPLE",rows,"121 deletions",cert,flush=True);return
                old=len(extra)
                for l,r in bad:
                    cl=tuple(a for (i,j),a in A.items() if l>>i&1 and r>>j&1)
                    if cl not in extra: ss.add_clause(list(cl));extra.add(cl)
                assert len(extra)>old
        finally:
            timer.cancel()
'''
path = Path(mkdtemp(prefix="mixed15-"))/"experiment.py"
path.write_text(src)
print("module:",path,flush=True)
exec(src)
solve("matching",160)
solve("repeated-head",48)
solve("both",48)
```
