```python
from itertools import combinations, pairwise
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import gzip, hashlib, shutil
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import CNF
from pysat.card import CardEnc, EncType

out = Path(mkdtemp(prefix="r84t3-", dir=".")).resolve()
V = range(24)
edges = list(combinations(V, 2))
B = {e:k for k,e in enumerate(edges,1)}
def edge(i,j):
    return B[min(i,j),max(i,j)]
walk = (0,10,1,9,4,8,6,7)
split = [edge(i,j) for i,j in pairwise(walk)]
F = CNF()
for a,b,c,d in combinations(V,4):
    F.append([-edge(a,b),-edge(b,c),-edge(c,d),-edge(a,d)])

# Use exact threshold recurrences, with both directions of the equivalence.
T = {}
for d in range(1,24):
    for i in range(24-d):
        j=i+d
        for s in (0,1):
            carry=(i,j-1) if s==0 else (i+1,j)
            inner=(i+1,j) if s==0 else (i,j-1)
            for h in range(2,min(7,d+1)+1):
                t=T[s,i,j,h]=F.nv+1
                c=T.get((s,*carry,h))
                p=T.get((1-s,*inner,h-1))
                e=B[i,j]
                if c: F.append([-c,t])
                if h==2:
                    F.append([e,t])
                else:
                    assert p is not None
                    F.append([e,-p,t])
                    F.append([-t,T[s,i,j,h-1]])
                alt=[c] if c else []
                F.append([-t,*alt,-e])
                if h>2: F.append([-t,*alt,p])
            if d>=7: F.append([B[i,j],-T[1-s,*inner,7]])

# Orient each blue triangle a<b<c as a->b->c->a. These requirements
# cannot conflict on ij: common blue neighbors inside AND outside (i,j)
# would give a blue quadruple perimeter, irrespective of the color of ij.
# Consequently the blue in- and out-neighbors of every vertex are red
# cliques, and each set has size at most seven.
arc = {}
for i,j in edges:
    e=B[i,j]
    f=F.nv+1
    g=f+1
    arc[i,j],arc[j,i]=f,g
    F.extend([[-f,e],[-g,e],[-e,f,g],[-f,-g]])
    if j==i+1: F.append([-g])
    if (i,j)==(0,23): F.append([-f])

for a,b,c in combinations(V,3):
    tri=[-B[a,b],-B[b,c],-B[a,c]]
    for x,y in ((a,b),(b,c),(c,a)):
        F.append(tri+[arc[x,y]])

for v in V:
    neighbors=[x for x in V if x!=v]
    for side in (0,1):
        group={x:(arc[v,x] if side==0 else arc[x,v]) for x in neighbors}
        for x,y in combinations(neighbors,2):
            F.append([-group[x],-group[y],-B[x,y]])
        F.extend(CardEnc.atmost(list(group.values()),bound=7,top_id=F.nv,
                                encoding=EncType.seqcounter).clauses)

orders=((0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3))
for lo in V:
    for hi in range(lo+7,min(24,lo+11)):
        for mid in combinations(range(lo+1,hi),6):
            vs=(lo,*mid,hi)
            for order in orders:
                F.append([edge(vs[x],vs[y]) for x,y in pairwise(order)])

def certify(model,units):
    pos={x for x in model if x>0}
    assert all((u>0)==(abs(u) in pos) for u in units)
    mask=sum(1<<k for k in range(276) if k+1 in pos)
    print("CANDIDATE lex-pair LSB blue mask",hex(mask),flush=True)
    b=[[0]*24 for _ in V]
    for k,(i,j) in enumerate(edges):
        b[i][j]=b[j][i]=(mask>>k)&1
    n8=direct=reflected=n4=cycles=0
    for a,c,e,g,h,f,d,z in combinations(V,8):
        n8+=1
        direct+=not (b[a][z] or b[z][c] or b[c][d] or b[d][e] or b[e][f] or b[f][g] or b[g][h])
        reflected+=not (b[z][a] or b[a][d] or b[d][c] or b[c][f] or b[f][e] or b[e][h] or b[h][g])
    for a,c,d,z in combinations(V,4):
        n4+=1
        cycles+=b[a][c]*b[c][d]*b[d][z]*b[z][a]
    print("blue edges; 8-subsets/direct/reflected; 4-subsets/perimeters:",
          mask.bit_count(),n8,direct,reflected,n4,cycles,flush=True)
    assert (n8,direct,reflected,n4,cycles)==(735471,0,0,10626,0)
    (out/"witness.txt").write_text(hex(mask)+"\n")

def replay(path,C):
    additions=0
    digest=hashlib.sha256()
    with Minisat22() as ck, gzip.open(path,"rb") as stream:
        ok=True
        for c in C:
            if not ck.add_clause(c,no_return=False):
                ok=False
                break
        for line in stream:
            digest.update(line)
            if not line.strip() or line.startswith(b"d"): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            if ok and ck.propagate(assumptions=[-x for x in c])[0]:
                raise ValueError(("not RUP",additions+1,c))
            additions+=1
            if not c:
                print("CHECKED",path.name,"RUP additions",additions,
                      "SHA256 through empty clause",digest.hexdigest(),flush=True)
                return
            if ok: ok=ck.add_clause(c,no_return=False)
    raise ValueError("no empty clause")

def run(r,limit):
    units=[-x for x in split[:r-1]]+[split[r-1]]
    C=F.clauses+[[u] for u in units]
    t=monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        timer=Timer(limit,s.interrupt)
        timer.start()
        try:
            res=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("branch",r,"units",units,"status",res,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t,2),flush=True)
        if res is True: certify(s.get_model(),units)
        if res is False:
            p=out/f"branch{r}.drup.gz"
            s.prfile.seek(0)
            with gzip.open(p,"wb",compresslevel=1) as gz:
                shutil.copyfileobj(s.prfile,gz,1024*1024)
                gz.write(b"\n0\n")
            print("retained",p,"bytes",p.stat().st_size,flush=True)
    if res is False: replay(p,C)
    return res

F.to_file(str(out/"oriented.cnf"))
print("artifacts",out,"variables",F.nv,"clauses",len(F.clauses),flush=True)
start=monotonic()
for r,limit in [(3,140),(2,55),(1,30)]:
    remaining=235-(monotonic()-start)
    if remaining<8 or run(r,min(limit,remaining)) is True: break
```
