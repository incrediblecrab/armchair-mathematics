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
n = 22
V = range(n)
pairs = list(combinations(V,2))
B = {2:3,3:5,4:8,5:10,6:13,7:15,8:18,9:20}
facts = {
    4:[(0,1),(0,2),(5,6)],5:[(7,8)],
    6:[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(8,11),(9,10),(9,11),(10,11)],
    7:[(12,13)],
    8:[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),
       (2,4),(11,16),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    9:[(17,18)]}

def build(delta):
    f,p=CNF(),IDPool()
    E={q:p.id() for q in pairs}
    def edge(i,j): return E[min(i,j),max(i,j)]
    def add(*c): f.append(list(c))
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    # Saturation at every vertex makes its closed two-neighborhood all
    # of K22. In particular 1 + d(v)*Delta >= 22, and any subset C of
    # neighbors of v can collectively cover at most |C|*(Delta-1)
    # vertices outside its closed neighborhood.
    degmin=(21+delta-1)//delta
    for v in V:
        xs=[edge(v,h) for h in V if h!=v]
        f.extend(CardEnc.atmost(xs,bound=delta,vpool=p,encoding=EncType.seqcounter).clauses)
        f.extend(CardEnc.atleast(xs,bound=degmin,vpool=p,encoding=EncType.seqcounter).clauses)
    for i,j in pairs:
        ws=[]
        for h in V:
            if h in (i,j): continue
            z=p.id(); ws.append(z)
            add(-z,edge(i,h)); add(-z,edge(j,h))
        add(E[i,j],*ws)
    ws=[]
    for i,j in combinations(range(1,n),2):
        z=p.id(); ws.append(z)
        add(-z,-E[0,i]); add(-z,-E[0,j]); add(-z,E[i,j])
    add(*ws)

    I,M,D,T={},{},{},{}
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            w=D[i,j]=p.id()
            terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
            for h in terms: add(-h,w)
            add(-w,*terms)
            if span>=9: add(w)
            for k in range(2,min(10,span+1)+1):
                for d in (0,1):
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,h=(i+1,j) if d==0 else (i,j-1)
                    z=I[k,d,i,j]=p.id(); m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==10: add(-m)
                    elif span+1>=B[k]: add(m)
                    old=I.get((k,d,a,b))
                    omit=[old] if old else []
                    if old:
                        add(-old,z)
                        add(-M[k,d,c,h],m); add(-M[k,d,a,b],m)
                        add(-m,z,M[k,d,c,h])
                    else: add(-m,z)
                    add(-z,*omit,-E[i,j])
                    if k==2: add(E[i,j],z)
                    else:
                        tail=I[k-1,1-d,c,h]
                        add(E[i,j],-tail,z); add(-z,*omit,tail)
                        add(-z,I[k-1,d,i,j])
                        add(-m,M[k-1,d,i,j]); add(-m,M[k-1,1-d,i,j])
                        if span>=B[k-1]+delta:
                            add(z)
                    if k in facts and span+1==B[k]-1:
                        vs=list(range(i,j+1))[::1 if d==0 else -1]
                        for u,v in facts[k]: add(m,-edge(vs[u],vs[v]))
    for i,j in pairs:
        for c in range(i+1,j+1):
            for k in range(2,10):
                if i<c-1 and (k,1,c,j) in M:
                    add(-D[i,c-1],-M[k,1,c,j],M[k+1,0,i,j])
                if c<j and (k,0,i,c-1) in M:
                    add(-D[c,j],-M[k,0,i,c-1],M[k+1,1,i,j])
    for k in range(2,10):
        for d in (0,1):
            for i,j in pairs:
                s,o=(i,n-j) if d==0 else (n-1-j,i+1)
                if s<(k-1)//2 or o<k//2: continue
                z=T[k,d,i,j]=p.id()
                if k==2: add(E[i,j],z)
                else:
                    a,b=(i-1,j) if d==0 else (i,j+1)
                    h=T.get((k-1,1-d,a,b))
                    if h: add(E[i,j],-h,z)
                a,b=(i,j-1) if d==0 else (i+1,j)
                h=I.get((11-k,d,a,b))
                if h: add(-z,-h)
    for (k,d,i,j),z in T.items():
        a,b=(i,j+1) if d==0 else (i-1,j)
        h=T.get((k,d,a,b))
        if h: add(-h,z)

    # Transfer ordered critical graphs to the exact red neighbors of v.
    # Instead of expanding over all subsets, use the number of BLUE
    # omissions (bounded by Delta) while scanning outward from v. If
    # I[k+1] is false, its red-neighbor subsequence avoids the opposite
    # P_k. At the critical size B[k]-1, specific ranks must be red.
    for d in (0,1):
        for v in V:
            side=list(range(v+1,n)) if d==0 else list(range(v-1,-1,-1))
            rows=[{}]
            for i,h in enumerate(side):
                old=rows[-1]; cur={}
                for q in range(1,min(delta+1,i+1)+1):
                    z=cur[q]=p.id()
                    prev=old.get(q)
                    if prev: add(-prev,z)
                    lower=[old[q-1]] if q>1 else []
                    add(-edge(v,h),*[-x for x in lower],z)
                    add(-z,*([prev] if prev else []),edge(v,h))
                    if lower: add(-z,*([prev] if prev else []),lower[0])
                rows.append(cur)
            for L in range(2,len(side)+1):
                i,j=sorted((v,side[L-1]))
                for k,need in B.items():
                    if L<need-1: continue
                    z=I[k+1,d,i,j]
                    def below(q):
                        if q>min(delta,L): return []
                        return [rows[L][q]]
                    # If L minus the number of blue neighbors is at
                    # least need, there is a path starting at v.
                    if L>=need:
                        add(z,*below(L-need+1))
                    if k not in facts or not need-1<=L<=need+2: continue
                    skip=L-(need-1)
                    for a,b in facts[k]:
                        # In side order the critical path is reflected.
                        aa,bb=need-2-b,need-2-a
                        for sa in range(skip+1):
                            for sb in range(sa,skip+1):
                                u,w=aa+sa,bb+sb
                                guards=[z,*below(skip+1),edge(v,side[u]),edge(v,side[w])]
                                # Exactly sa and sb blue omissions strictly
                                # before each selected red endpoint.
                                for idx,num in ((u,sa),(w,sb)):
                                    if num: guards.append(-rows[idx][num])
                                    if num+1 in rows[idx]: guards.append(rows[idx][num+1])
                                add(*guards,-edge(side[u],side[w]))
    # These are consequences previously checked for saturated K22:
    # both end triples red, and neither end eight can be entirely red.
    add(-D[0,2]); add(-D[19,21]); add(D[0,7]); add(D[14,21])
    return f,E

def recount(E,model):
    blue={ij for ij,z in E.items() if z in model}
    def b(i,j): return (min(i,j),max(i,j)) in blue
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=(t,tuple(9-i for i in t)); hits=[0,0]
    ten=tri=triples=0
    for s in combinations(V,10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(s[a],s[c]) for a,c in zip(o,o[1:]))
    for i,j,k in combinations(V,3):
        triples+=1; tri+=b(i,j) and b(i,k) and b(j,k)
    print("BLUE",sorted(blue),"ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(delta,seconds):
    f,E=build(delta)
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"; f.to_file(str(path))
        with path.open("rb") as fp: ch=hashlib.file_digest(fp,"sha256").hexdigest()
    print("all12 maximum degree <=",delta,f.nv,len(f.clauses),ch,flush=True)
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(seconds,start+270-monotonic())),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print("status",ans,s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(E,set(s.get_model())); return "SAT"
        if ans is None: return "open"
        s.prfile.seek(0)
        ph=hashlib.file_digest(s.prfile,"sha256").hexdigest()
        s.prfile.seek(0)
        with Minisat22(bootstrap_with=f.clauses) as chk:
            bad=not chk.propagate()[0]; cnt=0
            for line in s.prfile:
                if line.startswith(b"d"): continue
                c=list(map(int,line.split()))
                if not c: continue
                assert c.pop()==0
                if not bad and chk.propagate(assumptions=[-u for u in c])[0]:
                    raise RuntimeError(("RUP failure",delta,cnt+1,c))
                cnt+=1
                if not c: break
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>start+289:
                    print("INCOMPLETE",delta,cnt,ph,flush=True); return "unchecked"
            else: assert bad
            print("VERIFIED",delta,cnt,ph,"elapsed",round(monotonic()-start,2),flush=True)
            return "verified"

for delta,seconds in [(5,36),(6,68),(7,75),(9,90)]:
    if monotonic()>start+261: break
    if trial(delta,seconds)=="SAT": break
```
