```python
from itertools import combinations
from threading import Timer
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import hashlib, shutil
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
bounds = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15}  # Independently checked in turn 3.

def build(n,K,both,root):
    V=range(n)
    pairs=list(combinations(V,2))
    p,f=IDPool(),CNF()
    E={q:p.id() for q in pairs}
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    def add(*c):
        f.append(list(c))
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for i in V:
        f.extend(CardEnc.atmost([edge(i,j) for j in V if i!=j],bound=K-1,
                                vpool=p,encoding=EncType.seqcounter).clauses)

    # D[i,j] is true exactly when [i,j] contains a blue edge.
    D={}
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            z=D[i,j]=p.id()
            terms=[E[i,j]]
            if span>1:
                terms.extend([D[i+1,j],D[i,j-1]])
            for h in terms:
                add(-h,z)
            add(-z,*terms)
            if span>=K-1:
                add(z)

    # I: k-path starting at the indicated extremity of the interval.
    # M: k-path of the indicated orientation anywhere in the interval.
    I,M={},{}
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            for k in range(2,min(K,span+1)+1):
                for d in (0,1):
                    z=I[k,d,i,j]=p.id()
                    m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==K and (both or d==0):
                        add(-m)
                    if k in bounds and span+1>=bounds[k]:
                        add(m)
                    if k>2:
                        add(-z,I[k-1,d,i,j])
                        add(-m,M[k-1,d,i,j])
                        add(-m,M[k-1,1-d,i,j])
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,e=(i+1,j) if d==0 else (i,j-1)
                    if (k,d,a,b) in I:
                        add(-I[k,d,a,b],z)
                        add(-M[k,d,a,b],m)
                        add(-M[k,d,c,e],m)
                        add(-m,z,M[k,d,c,e])
                    else:
                        add(-m,z)
                    if k==2:
                        add(E[i,j],z)
                    else:
                        add(E[i,j],-I[k-1,1-d,c,e],z)
                    if k==span+1:
                        add(D[i,j],z)

    # A blue pair on the left can prepend one vertex to ANY right-starting
    # interior path: the two ends cannot both be blue to its start. The
    # pair's positions and the interior start need not be selected in SAT.
    for i,j in pairs:
        for cut in range(i+1,j+1):
            a,b=(i,cut-1)
            c,e=(cut,j)
            for k in range(2,K):
                if a<b and (k,1,c,e) in M:
                    add(-D[a,b],-M[k,1,c,e],M[k+1,0,i,j])
                if c<e and (k,0,a,b) in M:
                    add(-D[c,e],-M[k,0,a,b],M[k+1,1,i,j])

    # Exact exterior prefix reachability (forward implications suffice).
    # In the single-orientation lemma the FIRST endpoint of the full path
    # must be left, so filter concatenations by prefix-length parity.
    T={}
    for k in range(2,K):
        for d in (0,1):
            for i,j in pairs:
                same,opp=(i,n-j) if d==0 else (n-1-j,i+1)
                if same<(k-1)//2 or opp<k//2:
                    continue
                z=T[k,d,i,j]=p.id()
                if k==2:
                    add(E[i,j],z)
                else:
                    a,b=(i-1,j) if d==0 else (i,j+1)
                    h=T.get((k-1,1-d,a,b))
                    if h:
                        add(E[i,j],-h,z)
                    add(-z,T[k-1,d,i,j])
                a,b=(i,j-1) if d==0 else (i+1,j)
                h=I.get((K+1-k,d,a,b))
                if h and (both or d==((k-1)%2)):
                    add(-h,-z)
    for (k,d,i,j),z in T.items():
        a,b=(i,j+1) if d==0 else (i-1,j)
        h=T.get((k,d,a,b))
        if h:
            add(-h,z)

    # If two blue-adjacent tips of length k are available outside a
    # window, any (K-k)-path of the opposite orientation there completes
    # a forbidden path. The path in M need not touch the window boundary.
    for i,j in pairs:
        if i+1>=j-1:
            continue
        for d in (0,1):
            for k in range(2,K-1):
                if not both and d!=(k-1)%2:
                    continue
                m=M.get((K-k,1-d,i+1,j-1))
                if not m:
                    continue
                vs=range(i+1) if d==0 else range(j,n)
                tips=[(v,T[(k,d,v,j) if d==0 else (k,d,i,v)]) for v in vs
                      if ((k,d,v,j) if d==0 else (k,d,i,v)) in T]
                for (u,s),(v,t) in combinations(tips,2):
                    add(-m,-s,-t,-edge(u,v))

    if root:
        # Exact projection of the free rooted-C5 witness onto edge variables:
        # a nonneighbor x of 0 has some common neighbor with 0 (root
        # saturation); some two such nonneighbors x<y form a blue edge.
        # Witnesses u for x and v for y MUST differ. Their orders are not
        # constrained in any way: this includes all 12 undirected orders.
        for x in range(1,n):
            ws=[]
            for h in range(1,n):
                if h==x:
                    continue
                w=p.id()
                ws.append(w)
                add(-w,E[0,h])
                add(-w,edge(x,h))
            add(E[0,x],*ws)
        ts=[]
        for x,y in combinations(range(1,n),2):
            t=p.id()
            ts.append(t)
            add(-t,-E[0,x])
            add(-t,-E[0,y])
            add(-t,E[x,y])
        add(*ts)
    return f,E,D

def recount(E,model):
    blue={e for e,z in E.items() if z in model}
    def b(x,y):
        return (min(x,y),max(x,y)) in blue
    for i,j in E:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in range(22)):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=[t,tuple(9-i for i in t)]
    hits=[0,0]
    ten=tri=triples=0
    for s in combinations(range(22),10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(s[a],s[c]) for a,c in zip(o,o[1:]))
    for i,j,k in combinations(range(22),3):
        triples+=1
        tri+=b(i,j) and b(i,k) and b(j,k)
    print("ten-subsets direct reflected triples triangles:",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(f,E,units,tag,budget,verify_budget):
    with TemporaryDirectory(prefix="strippair_") as folder:
        path=Path(folder)/"instance.cnf"
        g=CNF(from_clauses=f.clauses+[[u] for u in units])
        g.to_file(str(path))
        with path.open("rb") as fp:
            print(tag,"CNF",g.nv,len(g.clauses),hashlib.file_digest(fp,"sha256").hexdigest(),flush=True)
        with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
            timer=Timer(budget,s.interrupt)
            timer.start()
            try:
                ans=s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
            print(tag,"status",ans,"conflicts",s.accum_stats()["conflicts"],
                  "elapsed",round(monotonic()-start,2),flush=True)
            if ans is True:
                if len(E)==231:
                    recount(E,set(s.get_model()))
                return "SAT"
            if ans is None:
                return "open"
            s.prfile.seek(0)
            pf=Path(folder)/"proof"
            with pf.open("wb") as stream:
                shutil.copyfileobj(s.prfile,stream)
        with pf.open("rb") as stream:
            print("proof sha256",hashlib.file_digest(stream,"sha256").hexdigest(),flush=True)
        until=min(start+289,monotonic()+verify_budget)
        with Minisat22(bootstrap_with=CNF(from_file=str(path)).clauses) as chk,pf.open("rb") as stream:
            bad=not chk.propagate()[0]
            count=0
            for line in stream:
                if line.startswith(b"d"):
                    continue
                c=list(map(int,line.split()))
                if not c:
                    continue
                assert c.pop()==0
                if not bad and chk.propagate(assumptions=[-u for u in c])[0]:
                    raise ValueError((tag,"non-RUP",count+1,c))
                count+=1
                if not c:
                    print(tag,"verified RUP through empty clause",count,flush=True)
                    return "verified"
                if not bad:
                    bad=not chk.add_clause(c,no_return=False)
                if count%2048==0 and monotonic()>until:
                    print(tag,"RUP incomplete at",count,flush=True)
                    return "unchecked"
            assert bad
            print(tag,"verified root contradiction",count,flush=True)
            return "verified"

small,e,d=build(18,8,False,False)
if trial(small,e,[],"independent ordered P8 on K18",35,35)=="verified":
    bounds[8]=18
del small
f,e,d=build(22,10,True,True)
# Lossless subdivision by whether each extreme pair is blue. No coloring
# is identified with its reflection; all four cases are distinct.
for left,right in [(True,True),(True,False),(False,True),(False,False)]:
    remaining=start+282-monotonic()
    if remaining<8:
        break
    units=[e[0,1]*(1 if left else -1),e[20,21]*(1 if right else -1)]
    status=trial(f,e,units,"rooted all12 corners %d%d"%(left,right),
                 min(68,remaining-6),min(36,remaining-3))
    if status=="SAT":
        break
```
