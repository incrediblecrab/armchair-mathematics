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
B = {1:1,2:3,3:5,4:8,5:10,6:13,7:15,8:18,9:20}

def build(l,r):
    f,p = CNF(),IDPool()
    E = {ij:p.id() for ij in pairs}
    def edge(i,j): return E[min(i,j),max(i,j)]
    def add(*c): f.append(list(c))
    def cap(xs,b):
        if len(xs)>b:
            f.extend(CardEnc.atmost(xs,bound=b,vpool=p,encoding=EncType.seqcounter).clauses)
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for v in V:
        cap([edge(v,h) for h in V if h!=v],9)

    # Every red edge in either end clique must have a common blue
    # neighbor in a saturated witness. Also saturate at the root.
    for i,j in pairs:
        if i!=0 and j>=l and i<n-r: continue
        ws=[]
        for h in V:
            if h in (i,j): continue
            if (i<l and h<l) or (j>=n-r and h>=n-r): continue
            w=p.id(); ws.append(w)
            add(-w,edge(i,h)); add(-w,edge(j,h))
        add(E[i,j],*ws)
    ws=[]
    for i,j in combinations(range(1,n),2):
        if j<l or i>=n-r: continue
        w=p.id(); ws.append(w)
        add(-w,-E[0,i]); add(-w,-E[0,j]); add(-w,E[i,j])
    add(*ws)

    I,M,D,T={},{},{},{}
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            w=D[i,j]=p.id()
            terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
            for h in terms: add(-h,w)
            add(-w,*terms)
            for k in range(2,min(10,span+1)+1):
                for d in (0,1):
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,h=(i+1,j) if d==0 else (i,j-1)
                    z=I[k,d,i,j]=p.id()
                    m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==10: add(-m)
                    elif span+1>=B[k]: add(m)
                    old=I.get((k,d,a,b))
                    omit=[old] if old else []
                    if old:
                        add(-old,z)
                        add(-M[k,d,c,h],m)
                        add(-M[k,d,a,b],m)
                        add(-m,z,M[k,d,c,h])
                    else: add(-m,z)
                    add(-z,*omit,-E[i,j])
                    if k==2: add(E[i,j],z)
                    else:
                        tail=I[k-1,1-d,c,h]
                        add(E[i,j],-tail,z)
                        add(-z,*omit,tail)
                        add(-m,M[k-1,d,i,j])
                        add(-m,M[k-1,1-d,i,j])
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

    for i,j in pairs:
        if j<l or i>=n-r: add(-E[i,j])
    add(*[E[i,l] for i in range(l)])
    add(*[E[n-r-1,j] for j in range(n-r,n)])

    stats=[]
    for L,vs in ((l,list(V)),(r,list(reversed(V)))):
        outside=vs[L:]
        masks={}
        cuts=0
        for size in range(1,L+1):
            for U in combinations(range(L),size):
                # If s outside vertices are red to U[:s], start at the
                # largest of those s, alternate with U[:s], then finish
                # with the entire red end-clique tail past row U[s-1].
                best=len(outside)
                for s in range(1,min(5,size)+1):
                    if 2*s+L-1-U[s-1]>=10:
                        best=min(best,s-1)
                    if s<5:
                        best=min(best,s+B[10-2*s]-1)
                    else:
                        best=min(best,4)
                row=[]
                for h in outside:
                    if size==1:
                        z=-edge(vs[U[0]],h)
                    else:
                        prev=masks[U[:-1],h]
                        w=-edge(vs[U[-1]],h)
                        z=p.id()
                        add(-prev,-w,z)
                        add(-z,prev)
                        add(-z,w)
                    masks[U,h]=z
                    row.append(z)
                if best<len(outside):
                    cap(row,best); cuts+=1

                # Among columns red to U, any pair sharing a blue neighbor
                # is red-adjacent. Group by one such neighbor or, more
                # generally, by having a blue majority on a fixed triple.
                # Either group plus U is a red clique, hence has size <=9.
                bound=9-size
                if best<=bound or size<2: continue
                complement=[h for h in range(L) if h not in U]
                for S in [(h,) for h in complement]+list(combinations(complement,3)):
                    mark=[]
                    for h,z in zip(outside,row):
                        q=p.id(); mark.append(q)
                        ss=[edge(vs[u],h) for u in S]
                        for votes in combinations(ss,len(S)//2+1):
                            add(-z,*[-x for x in votes],q)
                    cap(mark,bound); cuts+=1
        stats.append(cuts)
    return f,E,stats

def recount(E,model):
    blue={ij for ij,z in E.items() if z in model}
    def b(i,j): return (min(i,j),max(i,j)) in blue
    for i,j in pairs:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in V):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=(t,tuple(9-i for i in t))
    hits=[0,0]; ten=tri=triples=0
    for s in combinations(V,10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(s[a],s[c]) for a,c in zip(o,o[1:]))
    for i,j,h in combinations(V,3):
        triples+=1; tri+=b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(l,r,seconds):
    f,E,cuts=build(l,r)
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"; f.to_file(str(path))
        with path.open("rb") as fp: ch=hashlib.file_digest(fp,"sha256").hexdigest()
    print("end lengths",l,r,"mask caps",cuts,"CNF",f.nv,len(f.clauses),ch,flush=True)
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(seconds,start+276-monotonic())),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print("status",ans,s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(E,set(s.get_model()))
            return "SAT"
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
                    raise RuntimeError(("RUP failure",l,r,cnt+1,c))
                cnt+=1
                if not c: break
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>start+290:
                    print("INCOMPLETE",l,r,cnt,ph,flush=True)
                    return "unchecked"
            else: assert bad
            print("VERIFIED",l,r,cnt,ph,"elapsed",round(monotonic()-start,2),flush=True)
            return "verified"

for l,r,seconds in [(7,7,100),(7,6,55),(7,5,45),(6,3,30),(3,3,40)]:
    if monotonic()>start+267: break
    if trial(l,r,seconds)=="SAT": break
```
