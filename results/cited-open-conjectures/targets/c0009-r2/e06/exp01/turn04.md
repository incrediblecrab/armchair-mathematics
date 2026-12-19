```python
from itertools import combinations, pairwise
from functools import lru_cache
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
import gzip, hashlib, shutil
from pysat.formula import CNF
from pysat.solvers import Glucose4, Minisat22

out = Path(mkdtemp(prefix="r84t4-", dir=".")).resolve()
V = range(24)
edges = list(combinations(V, 2))
B = {e:k for k,e in enumerate(edges,1)}
def edge(i,j):
    return B[min(i,j),max(i,j)]
walk = (0,10,1,9,4,8,6,7)
split = [edge(i,j) for i,j in pairwise(walk)]
F = CNF(from_clauses=[[-B[a,b],-B[b,c],-B[c,d],-B[a,d]]
                       for a,b,c,d in combinations(V,4)])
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
                if c: F.append([-c,t])
                if h==2:
                    F.append([B[i,j],t])
                else:
                    p=T[1-s,*inner,h-1]
                    F.append([B[i,j],-p,t])
                    F.append([-t,T[s,i,j,h-1]])
                alt=[c] if c else []
                F.append([-t,*alt,-B[i,j]])
                if h>2: F.append([-t,*alt,p])
            if d>=7: F.append([B[i,j],-T[1-s,*inner,7]])

arc={}
for i,j in edges:
    a,b=F.nv+1,F.nv+2
    arc[i,j],arc[j,i]=a,b
    F.extend([[-a,B[i,j]],[-b,B[i,j]],[-B[i,j],a,b],[-a,-b]])
    if j==i+1: F.append([-b])
    if (i,j)==(0,23): F.append([-a])

for a,b,c in combinations(V,3):
    tri=[-B[a,b],-B[b,c],-B[a,c]]
    for x,y in ((a,b),(b,c),(c,a)): F.append(tri+[arc[x,y]])

# At v list its blue neighbors starting immediately after v cyclically.
# A blue edge among them can ONLY go from an earlier OUT to a later IN:
# every blue triangle is oriented in cyclic order. Thus IN* OUT* is a
# red clique, even when the subsequence wraps past vertex 23.
for v in V:
    cyc=[(v+k)%24 for k in range(1,24)]
    for j,x in enumerate(cyc):
        for y in cyc[j+1:]:
            F.extend([[-B[x,y] if x<y else -B[y,x],-B[min(v,x),max(v,x)],
                       -B[min(v,y),max(v,y)],arc[v,x]],
                      [-edge(x,y),-edge(v,x),-edge(v,y),arc[y,v]]])
    prevI,prevM={},{}
    for t,x in enumerate(cyc,1):
        I,M={},{}
        inc,og=arc[x,v],arc[v,x]
        for h in range(1,min(7,t)+1):
            u,w=F.nv+1,F.nv+2
            I[h],M[h]=u,w
            F.append([-u,w])
            if h in prevI:
                F.extend([[-prevI[h],u],[-prevM[h],w]])
            if h==1:
                F.extend([[-inc,u],[-og,w]])
            else:
                F.extend([[-inc,-prevI[h-1],u],[-og,-prevM[h-1],w]])
        if 7 in prevI:
            F.extend([[-inc,-prevI[7]],[-og,-prevM[7]]])
        prevI,prevM=I,M

# Independently enumerate the locally admissible degree-13 and degree-14
# words, including the position of v in the natural (red-path) order.
# These counts concern forced edges only, not full colorings.
def good(bits,cut):
    m=len(bits)
    L=[[1]*m for _ in range(m)]
    R=[[1]*m for _ in range(m)]
    for d in range(1,m):
        for i in range(m-d):
            j=i+d
            a,b=(j,i) if i<cut<=j else (i,j)
            mandatory=not (bits[a]==0 and bits[b]==1)
            x,y=L[i][j-1],R[i+1][j]
            L[i][j]=max(x,1+y) if mandatory else x
            R[i][j]=max(y,1+x) if mandatory else y
            if max(L[i][j],R[i][j])>=8: return False
    return True

for m in (13,14):
    counts=[0]*(m+1)
    for k in range(m-7,8):
        for ins in combinations(range(m),k):
            ones=set(ins)
            bits=tuple(int(j in ones) for j in range(m))
            for cut in range(m+1):
                counts[cut]+=good(bits,cut)
    print("degree",m,"admissible OUT/IN words by number before v",counts,flush=True)

# Rank-eight clique clauses for same-direction neighbors are also useful
# in binary form: if two neighbors are both OUT or both IN they are red.
for v in V:
    for x,y in combinations([u for u in V if u!=v],2):
        F.extend([[-arc[v,x],-arc[v,y],-B[x,y]],[-arc[x,v],-arc[y,v],-B[x,y]]])

orders=((0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3))
for lo in V:
    for hi in range(lo+7,min(24,lo+11)):
        for mid in combinations(range(lo+1,hi),6):
            vs=(lo,*mid,hi)
            for order in orders: F.append([edge(vs[x],vs[y]) for x,y in pairwise(order)])

def certify(model,units):
    pos={x for x in model if x>0}
    assert all((u>0)==(abs(u) in pos) for u in units)
    mask=sum(1<<k for k in range(276) if k+1 in pos)
    print("candidate lex-pair LSB blue mask",hex(mask),flush=True)
    b=[[0]*24 for _ in V]
    for k,(i,j) in enumerate(edges): b[i][j]=b[j][i]=(mask>>k)&1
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
    # Rebuild periodically from the still-live clauses: ignoring all
    # deletions indefinitely makes long proofs unnecessarily expensive.
    ck=Minisat22(bootstrap_with=C)
    live=Counter()
    ok=True
    count=0
    digest=hashlib.sha256()
    try:
        with gzip.open(path,"rb") as stream:
            for line in stream:
                digest.update(line)
                tok=line.split()
                if not tok: continue
                delete=tok[0]==b"d"
                nums=list(map(int,tok[int(delete):]))
                assert nums.pop()==0
                key=tuple(sorted(nums))
                if delete:
                    if key in live:
                        live[key]-=1
                        if not live[key]: del live[key]
                    continue
                if ok and ck.propagate(assumptions=[-x for x in nums])[0]:
                    raise ValueError(("not RUP",count+1,nums))
                count+=1
                if not nums:
                    print("REPLAYED",path.name,"additions",count,"SHA256 through empty",
                          digest.hexdigest(),flush=True)
                    return
                live[key]+=1
                if ok: ok=ck.add_clause(nums,no_return=False)
                if count%20000==0 and ok:
                    ck.delete()
                    ck=Minisat22(bootstrap_with=C)
                    for c in live:
                        if not ck.add_clause(c,no_return=False):
                            ok=False
                            break
    finally:
        ck.delete()
    raise ValueError("missing empty clause")

print("artifacts",out,"variables",F.nv,"clauses",len(F.clauses),flush=True)
F.to_file(str(out/"cut-cliques.cnf"))
start=monotonic()
for r,limit in [(3,95),(2,40),(1,30)]:
    units=[-x for x in split[:r-1]]+[split[r-1]]
    C=F.clauses+[[u] for u in units]
    seconds=min(limit,185-(monotonic()-start))
    if seconds<5: break
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try: res=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("branch",r,"units",units,"status",res,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if res is True:
            certify(s.get_model(),units)
            break
        if res is False:
            p=out/f"branch{r}.drup.gz"
            s.prfile.seek(0)
            with gzip.open(p,"wb",compresslevel=1) as gz:
                shutil.copyfileobj(s.prfile,gz,1024*1024)
                gz.write(b"\n0\n")
            print("retained",p,"compressed bytes",p.stat().st_size,flush=True)
    if res is False: replay(p,C)
```
