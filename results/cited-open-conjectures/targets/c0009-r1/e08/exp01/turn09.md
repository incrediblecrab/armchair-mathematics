```python
from itertools import combinations
from threading import Timer
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import hashlib, shutil
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

start = monotonic()
B = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18}
# Each entry below was certified for one orientation in turn 7.
boundary = {
    (3,4):[22,28,30,44,45,50,51],
    (4,7):[4,14,22,26,28],
    (5,9):[4,6,7,10,12,13,14,18,19,20,22,24,25,26,28,30],
    (6,12):[6,14,22,24,26,28,30],
    (7,14):[4,6,7,10,12,13,14,16,18,19,20,22,24,25,26,28,30],
    (8,17):[6,14,22,26,28,30],
}
pos = list(combinations(range(4),2))
forced = {}

def build(n,K,both=False,root=False):
    p,f = IDPool(),CNF()
    pairs = list(combinations(range(n),2))
    E = {ij:p.id() for ij in pairs}
    I,M,D,T = {},{},{},{}
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    def add(*c):
        f.append(list(c))
    for i,j,h in combinations(range(n),3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            z=D[i,j]=p.id()
            terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
            for h in terms:
                add(-h,z)
            add(-z,*terms)
            if span+1>=K:
                add(z)
            for k in range(2,min(K,span+1)+1):
                for d in (0,1):
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,e=(i+1,j) if d==0 else (i,j-1)
                    z=I[k,d,i,j]=p.id()
                    m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==K and (both or d==0):
                        add(-m)
                    if k<K and B.get(k,n+1)<=span+1:
                        add(m)
                    old=I.get((k,d,a,b))
                    omit=[old] if old else []
                    if old:
                        add(-old,z)
                        add(-M[k,d,c,e],m)
                        add(-M[k,d,a,b],m)
                        add(-m,z,M[k,d,c,e])
                    else:
                        add(-m,z)
                    add(-z,*omit,-E[i,j])
                    if k==2:
                        add(E[i,j],z)
                    else:
                        tail=I[k-1,1-d,c,e]
                        add(E[i,j],-tail,z)
                        add(-z,*omit,tail)
                        add(-z,I[k-1,d,i,j])
                        add(-m,M[k-1,d,i,j])
                        add(-m,M[k-1,1-d,i,j])
                    if k==span+1:
                        add(D[i,j],z)
    for i,j in pairs:
        for c in range(i+1,j+1):
            for k in range(2,K):
                if i<c-1 and (k,1,c,j) in M:
                    add(-D[i,c-1],-M[k,1,c,j],M[k+1,0,i,j])
                if c<j and (k,0,i,c-1) in M:
                    add(-D[c,j],-M[k,0,i,c-1],M[k+1,1,i,j])

    # Exact exterior prefix semantics can be used as the satisfying
    # extension of these implications. Concatenation shares one vertex.
    for k in range(2,K):
        for d in (0,1):
            for i,j in pairs:
                s,o=(i,n-j) if d==0 else (n-1-j,i+1)
                if s<(k-1)//2 or o<k//2:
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
                if h and (both or d==(k-1)%2):
                    add(-z,-h)
    for (k,d,i,j),z in T.items():
        a,b=(i,j+1) if d==0 else (i-1,j)
        h=T.get((k,d,a,b))
        if h:
            add(-h,z)

    # In a path-free interval EVERY ordered m-subset obeys each previously
    # proved forced color, including subsets that skip internal positions.
    for (k,m),facts in forced.items():
        if k>K or m>n:
            continue
        for span in range(m-1,min(n-1,B.get(k,n+1)-2)+1):
            for i in range(n-span):
                j=i+span
                for d in (0,1):
                    z=M[k,d,i,j]
                    window=list(range(i,j+1))
                    if d:
                        window.reverse()
                    for a,b,blue in facts:
                        extra=len(window)-m
                        for sa in range(extra+1):
                            for sb in range(sa,extra+1):
                                h=edge(window[a+sa],window[b+sb])
                                add(z,h if blue else -h)
    # Critical four-position signatures: for size B[k]-1 only the
    # whole window matters (larger windows already force M).
    for (k,m),allowed in boundary.items():
        if m>n or k>K:
            continue
        for i in range(n-m+1):
            j=i+m-1
            for d,vs in ((0,(i,i+1,j-1,j)),(1,(j,j-1,i+1,i))):
                q=[edge(vs[a],vs[b]) for a,b in pos]
                for mask in range(64):
                    if mask not in allowed:
                        add(M[k,d,i,j],*[(-v if mask&(1<<a) else v) for a,v in enumerate(q)])

    if root:
        for i in range(n):
            f.extend(CardEnc.atmost([edge(i,j) for j in range(n) if j!=i],
                                     bound=9,vpool=p,encoding=EncType.seqcounter).clauses)
        for i in range(1,n):
            ws=[]
            for h in range(1,n):
                if h!=i:
                    z=p.id()
                    ws.append(z)
                    add(-z,E[0,h])
                    add(-z,edge(i,h))
            add(E[0,i],*ws)
        ts=[]
        for i,j in combinations(range(1,n),2):
            z=p.id()
            ts.append(z)
            add(-z,-E[0,i])
            add(-z,-E[0,j])
            add(-z,E[i,j])
        add(*ts)
    return f,E

def limited(s,deadline):
    timer=Timer(max(.05,deadline-monotonic()),s.interrupt)
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def certify(f,tag,solve_end,check_end):
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        ans=limited(s,solve_end)
        print(tag,"status",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            return set(s.get_model())
        if ans is None:
            return None
        s.prfile.seek(0)
        ph=hashlib.file_digest(s.prfile,"sha256").hexdigest()
        s.prfile.seek(0)
        print(tag,"proof",ph,flush=True)
        # Rebuild periodically, keeping all input clauses but discarding
        # deleted learned clauses. Only already RUP-checked additions are
        # ever inserted into the independent propagation engine.
        chk=Minisat22(bootstrap_with=f.clauses)
        active={}
        bad=not chk.propagate()[0]
        cnt=0
        try:
            for line in s.prfile:
                parts=line.split()
                if not parts:
                    continue
                deletion=parts[0]==b"d"
                c=tuple(map(int,parts[1:] if deletion else parts))
                assert c and c[-1]==0
                c=c[:-1]
                key=tuple(sorted(c))
                if deletion:
                    active.pop(key,None)
                    continue
                if not bad and chk.propagate(assumptions=[-x for x in c])[0]:
                    raise RuntimeError(("RUP failure",tag,cnt+1,c))
                cnt+=1
                if not c:
                    print(tag,"verified through empty",cnt,"elapsed",round(monotonic()-start,2),flush=True)
                    return False
                active[key]=c
                if not bad:
                    bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>check_end:
                    print(tag,"proof incomplete",cnt,flush=True)
                    return None
                if cnt%32768==0 and not bad:
                    chk.delete()
                    chk=Minisat22(bootstrap_with=f.clauses)
                    chk.append_formula(active.values())
                    bad=not chk.propagate()[0]
            assert bad
            print(tag,"verified at root",cnt,flush=True)
            return False
        finally:
            chk.delete()

def profile(k,m,secs):
    # Compute the backbone on *all* edge ranks simultaneously. The final
    # single disjunction says that at least one alleged forced color fails.
    # An UNSAT certificate checks all reported colors at once.
    f,E=build(m,k)
    until=monotonic()+secs
    cand=None
    models=0
    with Glucose4(bootstrap_with=f.clauses) as s:
        while monotonic()<until:
            ans=limited(s,until)
            if ans is not True:
                break
            model=set(s.get_model())
            assignment={z if z in model else -z for z in E.values()}
            cand=assignment if cand is None else cand&assignment
            models+=1
            if not cand:
                print("no forced edges",k,m,"models",models,flush=True)
                return
            s.add_clause(sorted(-z for z in cand))
    if not cand:
        print("profile open",k,m,flush=True)
        return
    f.append(sorted(-z for z in cand))
    tag=("rank profile",k,m)
    if certify(f,tag,monotonic()+secs,min(start+171,monotonic()+3*secs+3)) is False:
        facts=[(i,j,int(z in cand)) for (i,j),z in E.items() if z in cand or -z in cand]
        forced[k,m]=facts
        print("FORCED",k,m,"models",models,"facts",facts,flush=True)

for k in range(3,9):
    for m in sorted(set([max(k,B[k]-2),B[k]-1])):
        if monotonic()-start<85:
            profile(k,m,min(10,1.65**(k-2)))

# K19 is the especially useful projection: a blue edge among the first
# three vertices forbids a right-starting P9 on the remaining nineteen.
# This calculation makes NO use of a reflective (9,3) bound.
if monotonic()-start<120:
    profile(9,19,19)

def recount(E,model):
    blue={e for e,z in E.items() if z in model}
    def b(i,j):
        return (min(i,j),max(i,j)) in blue
    for i,j in E:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in range(22)):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    paths=((0,9,1,8,2,7,3,6,4,5),(9,0,8,1,7,2,6,3,5,4))
    hits=[0,0]
    ten=tri=triples=0
    for t in combinations(range(22),10):
        ten+=1
        for d,o in enumerate(paths):
            hits[d]+=not any(b(t[a],t[c]) for a,c in zip(o,o[1:]))
    for i,j,h in combinations(range(22),3):
        triples+=1
        tri+=b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

f,E=build(22,10,True,True)
# Subdivide the still-open red/red branch by the first three vertices
# on each side. "1" means there is a blue edge on the indicated triple.
# All twelve free rooted cycle orders remain included in every branch.
f.append([-E[0,1]])
f.append([-E[20,21]])
for idx,(l,r) in enumerate(((1,1),(1,0),(0,1),(0,0))):
    if monotonic()>start+269:
        break
    g=CNF(from_clauses=f.clauses)
    for flag,q in ((l,[E[0,2],E[1,2]]),(r,[E[19,20],E[19,21]])):
        if flag:
            g.append(q)
        else:
            for z in q:
                g.append([-z])
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"
        g.to_file(str(path))
        with path.open("rb") as fp:
            print("RR triples",l,r,g.nv,len(g.clauses),
                  hashlib.file_digest(fp,"sha256").hexdigest(),flush=True)
    budget=min(38 if idx<3 else 62,max(1,(start+275-monotonic())/(4-idx)))
    ans=certify(g,("RR triples",l,r),monotonic()+budget,
                min(start+288,monotonic()+budget+30))
    if isinstance(ans,set):
        recount(E,ans)
        break
```
