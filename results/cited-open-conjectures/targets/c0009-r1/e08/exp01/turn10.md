```python
from itertools import combinations
from threading import Timer
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import hashlib
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
B = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18}
# RUP-checked one-orientation implications, turn 9. In particular the
# 9,19 implication is NOT the reported reflective 9,20 Ramsey result.
facts = {
    (4,7): [(0,1),(0,2),(5,6)],
    (5,9): [(7,8)],
    (6,12): [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),
              (8,11),(9,10),(9,11),(10,11)],
    (7,14): [(12,13)],
    (8,17): [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),
              (1,4),(1,5),(2,3),(2,4),(11,16),(12,15),(12,16),
              (13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    (9,19): [(17,18)]
}

def build(n,K,both,root):
    f,p = CNF(),IDPool()
    V = range(n)
    pairs = list(combinations(V,2))
    E = {ij:p.id() for ij in pairs}
    I,M,D,T = {},{},{},{}
    def e(i,j): return E[min(i,j),max(i,j)]
    def add(*c): f.append(list(c))
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            z=D[i,j]=p.id()
            terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
            for h in terms: add(-h,z)
            add(-z,*terms)
            if span+1>=K: add(z)
            for k in range(2,min(K,span+1)+1):
                for d in (0,1):
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,h=(i+1,j) if d==0 else (i,j-1)
                    z=I[k,d,i,j]=p.id()
                    m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==K and (both or d==0): add(-m)
                    if k<K and B.get(k,n+1)<=span+1: add(m)
                    old=I.get((k,d,a,b))
                    omit=[old] if old else []
                    if old:
                        add(-old,z)
                        add(-M[k,d,a,b],m)
                        add(-M[k,d,c,h],m)
                        add(-m,z,M[k,d,c,h])
                    else:
                        add(-m,z)
                    add(-z,*omit,-E[i,j])
                    if k==2:
                        add(E[i,j],z)
                    else:
                        tail=I[k-1,1-d,c,h]
                        add(E[i,j],-tail,z)
                        add(-z,*omit,tail)
                        add(-z,I[k-1,d,i,j])
                        add(-m,M[k-1,d,i,j])
                        add(-m,M[k-1,1-d,i,j])
            for (k,size),red in facts.items():
                if k>K or not size<=span+1<B.get(k,n+1): continue
                extra=span+1-size
                for d in (0,1):
                    m=M[k,d,i,j]
                    w=list(range(i,j+1))[::1 if d==0 else -1]
                    for a,b in red:
                        for x in range(extra+1):
                            for y in range(x,extra+1):
                                add(m,-e(w[a+x],w[b+y]))

    # A blue pair on one side can prepend one vertex to every properly
    # oriented path on the other side, irrespective of the tip color.
    for i,j in pairs:
        for c in range(i+1,j+1):
            for k in range(2,K):
                if i<c-1 and (k,1,c,j) in M:
                    add(-D[i,c-1],-M[k,1,c,j],M[k+1,0,i,j])
                if c<j and (k,0,i,c-1) in M:
                    add(-D[c,j],-M[k,0,i,c-1],M[k+1,1,i,j])

    for k in range(2,K):
        for d in (0,1):
            for i,j in pairs:
                s,o=(i,n-j) if d==0 else (n-1-j,i+1)
                if s<(k-1)//2 or o<k//2: continue
                z=T[k,d,i,j]=p.id()
                if k==2:
                    add(E[i,j],z)
                else:
                    a,b=(i-1,j) if d==0 else (i,j+1)
                    h=T.get((k-1,1-d,a,b))
                    if h: add(E[i,j],-h,z)
                    add(-z,T[k-1,d,i,j])
                a,b=(i,j-1) if d==0 else (i+1,j)
                h=I.get((K+1-k,d,a,b))
                if h and (both or d==(k-1)%2): add(-z,-h)
    for (k,d,i,j),z in T.items():
        a,b=(i,j+1) if d==0 else (i-1,j)
        h=T.get((k,d,a,b))
        if h: add(-h,z)

    # New: a four-endpoint red prefix is not necessary to force a
    # completion. If there are k-tips on the left AND (K-k)-starts on
    # the right, ALL joining edges between those sets must be blue.
    # A blue pair inside either set therefore rules out the other set.
    # Use an arbitrary exterior margin rather than a fixed preceding
    # endpoint: the inner path may use any vertices of the window.
    for i,j in pairs:
        if j-i<3: continue
        for d in (0,1):
            for k in range(2,K-1):
                if not both and d!=(k-1)%2: continue
                m=M.get((K-k,1-d,i+1,j-1))
                if not m: continue
                vs=range(i+1) if d==0 else range(j,n)
                tips=[(v,T[(k,d,v,j) if d==0 else (k,d,i,v)]) for v in vs
                      if ((k,d,v,j) if d==0 else (k,d,i,v)) in T]
                for (u,s),(v,t) in combinations(tips,2):
                    add(-m,-s,-t,-e(u,v))

    # Nonstarts, not just red neighbors of an extremity: the set of
    # vertices which cannot start an oriented k-path in an interval
    # itself avoids that orientation. For its last k-1 ranks tip=False
    # is automatic. Use critical forced edge colors on this subsequence.
    # The subsequence is ordered from the prospective starting side.
    for d in (0,1):
        for r in V:
            vs=list(range(r+1)) if d==0 else list(range(n-1,r-1,-1))
            for k,size in B.items():
                if k>=K or len(vs)<size: continue
                zs=[I.get((k,d,min(v,r),max(v,r))) for v in vs]
                lits=[z for z in zs if z]
                f.extend(CardEnc.atleast(lits,bound=len(vs)-size+1,
                                         vpool=p,encoding=EncType.seqcounter).clauses)
            for (k,size),red in facts.items():
                if k>K or len(vs)<size or len(vs)-size>2: continue
                for ss in combinations(vs,size):
                    if k==K and (both or d==0):
                        guards=[]
                    else:
                        guards=[I[k,d,min(v,r),max(v,r)] for v in ss if abs(v-r)+1>=k]
                    for a,b in red:
                        add(*guards,-e(ss[a],ss[b]))
    for v in V:
        f.extend(CardEnc.atmost([e(v,u) for u in V if u!=v],bound=K-1,
                                vpool=p,encoding=EncType.seqcounter).clauses)
    if root:
        # Projected rooted C5 with all twelve relative orders and all
        # four nonzero positions free; no reflection constraint.
        for x in range(1,n):
            ws=[]
            for h in range(1,n):
                if x!=h:
                    z=p.id()
                    ws.append(z)
                    add(-z,E[0,h])
                    add(-z,e(x,h))
            add(E[0,x],*ws)
        ts=[]
        for x,y in combinations(range(1,n),2):
            z=p.id()
            ts.append(z)
            add(-z,-E[0,x])
            add(-z,-E[0,y])
            add(-z,E[x,y])
        add(*ts)
    return f,E,D

def recount(E,model):
    blue={q for q,z in E.items() if z in model}
    def b(i,j): return (min(i,j),max(i,j)) in blue
    for i,j in E:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in range(22)):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=(t,tuple(9-i for i in t))
    hits=[0,0]
    ten=tri=triples=0
    for s in combinations(range(22),10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(s[a],s[c]) for a,c in zip(o,o[1:]))
    for i,j,k in combinations(range(22),3):
        triples+=1
        tri+=b(i,j) and b(i,k) and b(j,k)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(f,E,units,tag,solve_secs,check_secs):
    g=CNF(from_clauses=f.clauses+[[u] for u in units])
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"
        g.to_file(str(path))
        with path.open("rb") as fp:
            print(tag,"CNF",g.nv,len(g.clauses),hashlib.file_digest(fp,"sha256").hexdigest(),flush=True)
    with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(solve_secs,start+280-monotonic())),s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,"status",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            if len(E)==231: recount(E,set(s.get_model()))
            return "SAT"
        if ans is None: return "open"
        s.prfile.seek(0)
        ph=hashlib.file_digest(s.prfile,"sha256").hexdigest()
        print(tag,"proof",ph,flush=True)
        s.prfile.seek(0)
        until=min(start+290,monotonic()+check_secs)
        # Monotone checker. Do NOT rebuild: deleted reason clauses can
        # have supplied root units that Glucose does not re-emit.
        with Minisat22(bootstrap_with=g.clauses) as chk:
            bad=not chk.propagate()[0]
            cnt=0
            for line in s.prfile:
                if line.startswith(b"d"): continue
                c=list(map(int,line.split()))
                if not c: continue
                assert c.pop()==0
                if not bad and chk.propagate(assumptions=[-u for u in c])[0]:
                    raise RuntimeError(("RUP failure",tag,cnt+1,c))
                cnt+=1
                if not c:
                    print(tag,"verified RUP through empty",cnt,"elapsed",round(monotonic()-start,2),flush=True)
                    return "verified"
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>until:
                    print(tag,"RUP incomplete",cnt,flush=True)
                    return "unchecked"
            assert bad
            print(tag,"verified root contradiction",cnt,flush=True)
            return "verified"

# First certify the one-orientation lemma by a genuine partition:
# either some blue edge among the first three vertices or none.
f,E,D=build(20,9,False,False)
done=[]
for flag in (1,0):
    left=start+218-monotonic()
    if left<5: break
    done.append(trial(f,E,[D[0,2] if flag else -D[0,2]],("ordered9/20",flag),
                      min(55,left*.5),min(100,left)))
if done==["verified","verified"]:
    B[9]=20
    print("CERTIFIED: either blue extreme pair on K22 is impossible: the other"
          " twenty have an oppositely oriented red P9 and its start cannot"
          " be blue to both ends of the pair.",flush=True)
del f,E,D

f,E,D=build(22,10,True,True)
for l,r in [(1,1),(1,0),(0,1),(0,0)]:
    left=start+284-monotonic()
    if left<10: break
    units=[-E[0,1],-E[20,21],D[0,2] if l else -D[0,2],
           D[19,21] if r else -D[19,21]]
    status=trial(f,E,units,("rooted RR triples",l,r),min(40,left*.55),min(65,left))
    if status=="SAT": break
```
