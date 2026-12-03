```python
from itertools import combinations, product
from time import monotonic
from threading import Timer
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, shutil
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

start = monotonic()
print("Native proof checkers:", {s:shutil.which(s) for s in ("drat-trim","gratgen","lrat-check")}, flush=True)

# These are the independently certified one-orientation projections from
# turn 7, in lexicographic edge-bit order on first two / last two vertices.
B = {2:3,3:5,4:8,5:10,6:13,7:15,8:18}
raw = {
 (3,4):[22,28,30,44,45,50,51],
 (4,6):[4,5,6,7,10,12,13,14,18,19,20,22,24,25,26,28,30,42,44,45,50,51,52],
 (4,7):[4,14,22,26,28],
 (5,8):[0,4,5,6,7,8,9,10,12,13,14,16,17,18,19,20,22,24,25,26,28,30,42,44,45,50,51,52],
 (5,9):[4,6,7,10,12,13,14,18,19,20,22,24,25,26,28,30],
 (6,11):[0,4,6,7,8,10,12,13,14,16,18,19,20,22,24,25,26,28,30,42,44,45,50,51,52],
 (6,12):[6,14,22,24,26,28,30],
 (7,13):[0,2,4,5,6,7,8,9,10,12,13,14,16,17,18,19,20,22,24,25,26,28,30,42,44,45,50,51,52],
 (7,14):[4,6,7,10,12,13,14,16,18,19,20,22,24,25,26,28,30],
 (8,16):[0,2,4,6,7,8,10,12,13,14,16,17,18,19,20,22,24,25,26,28,30,42,44,45,50,51,52],
 (8,17):[6,14,22,26,28,30],
}
pos = list(combinations(range(4),2))
TF = {s for s in range(64) if not any(all(s & (1<<pos.index(q)) for q in combinations(t,2))
                                         for t in combinations(range(4),3))}
def cubes(allowed):
    result=[]
    for r in range(7):
        for js in combinations(range(6),r):
            mask=sum(1<<j for j in js)
            for bs in product(range(2),repeat=r):
                val=sum(b<<j for j,b in zip(js,bs))
                if any(s&mask==val for s in allowed) or not any(s&mask==val for s in TF):
                    continue
                if not any(mask&m==m and val&m==v for m,v in result):
                    result.append((mask,val))
    return result
lib={key:cubes(allowed) for key,allowed in raw.items()}

# New reduction: besides the two orientations D_0,D_1 in an interval,
# count starting vertices in every red neighborhood. If v is a candidate
# outer endpoint and s is an eligible start of a (k-1)-path in its red
# neighborhood, prepend v. Also use a 4-boundary projection on THAT
# neighborhood when its count falls just short of an unconditional bound.
def build(n,K,both,root):
    f,p=CNF(),IDPool()
    V=range(n)
    pairs=list(combinations(V,2))
    E={q:p.id() for q in pairs}
    I,M,D,T={},{},{},{}
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    def add(*c):
        f.append(list(c))
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for v in V:
        f.extend(CardEnc.atmost([edge(v,u) for u in V if u!=v],bound=K-1,vpool=p,
                                encoding=EncType.seqcounter).clauses)
    for span in range(1,n):
        for i in range(n-span):
            j=i+span
            D[i,j]=p.id()
            terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
            for h in terms:
                add(-h,D[i,j])
            add(-D[i,j],*terms)
            if span+1>=K:
                add(D[i,j])
            for k in range(2,min(K,span+1)+1):
                for d in (0,1):
                    a,b=(i,j-1) if d==0 else (i+1,j)
                    c,e=(i+1,j) if d==0 else (i,j-1)
                    z=I[k,d,i,j]=p.id()
                    m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==K and (both or d==0):
                        add(-m)
                    if B.get(k,n+1)<=span+1:
                        add(m)
                    if (k,d,a,b) in I:
                        old=I[k,d,a,b]
                        add(-old,z)
                        add(-M[k,d,c,e],m)
                        add(-M[k,d,a,b],m)
                        add(-m,z,M[k,d,c,e])
                    else:
                        old=None
                        add(-m,z)
                    # Equivalence, not just closure: either omit the opposite
                    # boundary or take it as the second vertex.
                    fallback=[old] if old else []
                    add(-z,*fallback,-E[i,j])
                    if k==2:
                        add(E[i,j],z)
                    else:
                        h=I[k-1,1-d,c,e]
                        add(E[i,j],-h,z)
                        add(-z,*fallback,h)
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
    for i,j,u,v in combinations(V,4):
        for (k,size),clauses in lib.items():
            if k>K or u-j+3<size or v-i+1>=B.get(k,n+1):
                continue
            for d,vs in ((0,(i,j,u,v)),(1,(v,u,j,i))):
                q=[edge(vs[a],vs[b]) for a,b in pos]
                for mask,val in clauses:
                    add(M[k,d,i,v],*[(-q[h] if val&(1<<h) else q[h])
                                      for h in range(6) if mask&(1<<h)])

    # For each possible outside vertex v and each contiguous slice of
    # its inward side, count red neighbors in that slice.
    for d in (0,1):
        for v in V:
            side=list(range(v+1,n)) if d==0 else list(range(v-1,-1,-1))
            rows={}
            for a in range(len(side)):
                prev={}
                for b in range(a,len(side)):
                    lit=edge(v,side[b])
                    cur={}
                    for h in range(1,b-a+2):
                        z=cur[h]=p.id()
                        if h in prev:
                            add(-prev[h],z)
                        add(lit,*([-prev[h-1]] if h>1 else []),z)
                    rows[a,b]=cur
                    prev=cur
                    if a==0:
                        i,j=sorted((v,side[b]))
                        for k,need in B.items():
                            if k<K and need in cur:
                                add(-cur[need],I[k+1,d,i,j])
            # For selected outer red neighbors a,b,c,e, complete the
            # m-subset by any m-4 red neighbors strictly between b,c.
            # The interior orientation is opposite to d, hence the reverse
            # order of the four positions in the oriented projection.
            for k in range(max(4,K-5),K):
                for (kk,m),cs in lib.items():
                    if kk!=k or m<5:
                        continue
                    for a,b,c,e in combinations(range(len(side)),4):
                        if a>1 or b-a>2 or e-c>2 or e+1>=B.get(k,n+1)+2:
                            continue
                        q0=rows.get((b+1,c-1),{}).get(m-4)
                        if not q0:
                            continue
                        vs=[side[h] for h in (e,c,b,a)]
                        q=[edge(vs[x],vs[y]) for x,y in pos]
                        i,j=sorted((v,side[e]))
                        guard=[I[k+1,d,i,j],-q0,*[edge(v,t) for t in vs]]
                        for mask,val in cs:
                            add(*guard,*[(-q[h] if val&(1<<h) else q[h])
                                         for h in range(6) if mask&(1<<h)])
    if root:
        # Projected rooted C5: xy blue outside N(0); each nonneighbor
        # of 0 has a common neighbor with 0. No restrictions on positions.
        for x in range(1,n):
            ws=[]
            for h in range(1,n):
                if x!=h:
                    w=p.id()
                    ws.append(w)
                    add(-w,E[0,h])
                    add(-w,edge(x,h))
            add(E[0,x],*ws)
        ts=[]
        for x,y in combinations(range(1,n),2):
            z=p.id()
            ts.append(z)
            add(-z,-E[0,x])
            add(-z,-E[0,y])
            add(-z,E[x,y])
        add(*ts)
    return f,E

def timed(s,secs):
    timer=Timer(max(.1,secs),s.interrupt)
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def recount(E,model):
    blue={e for e,h in E.items() if h in model}
    def b(i,j):
        return (min(i,j),max(i,j)) in blue
    for i,j in E:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in range(22)):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=(t,tuple(9-i for i in t))
    hits=[0,0]
    ten=tri=triples=0
    for a in combinations(range(22),10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(a[i],a[j]) for i,j in zip(o,o[1:]))
    for i,j,h in combinations(range(22),3):
        triples+=1
        tri+=b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(f,E,tag,secs,cksecs):
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"f.cnf"
        f.to_file(str(path))
        with path.open("rb") as fp:
            print(tag,f.nv,len(f.clauses),hashlib.file_digest(fp,"sha256").hexdigest(),flush=True)
        with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
            ans=timed(s,min(secs,start+274-monotonic()))
            print(tag,"status",ans,s.accum_stats(),"elapsed",round(monotonic()-start,2),flush=True)
            if ans is True and len(E)==231:
                recount(E,set(s.get_model()))
            if ans is not False:
                return False
            s.prfile.seek(0)
            print("DRUP sha256",hashlib.file_digest(s.prfile,"sha256").hexdigest(),flush=True)
            s.prfile.seek(0)
            deadline=min(start+290,monotonic()+cksecs)
            with Minisat22(bootstrap_with=CNF(from_file=str(path)).clauses) as chk:
                bad=not chk.propagate()[0]
                cnt=0
                for line in s.prfile:
                    if line.startswith(b"d"):
                        continue
                    c=list(map(int,line.split()))
                    assert c and c.pop()==0
                    if not bad and chk.propagate(assumptions=[-u for u in c])[0]:
                        raise ValueError((tag,"not RUP",cnt+1,c))
                    cnt+=1
                    if not c:
                        print(tag,"verified RUP",cnt,flush=True)
                        return True
                    if not bad:
                        bad=not chk.add_clause(c,no_return=False)
                    if cnt%2048==0 and monotonic()>deadline:
                        print("RUP incomplete",cnt,flush=True)
                        return False
                assert bad
                print(tag,"verified root contradiction",cnt,flush=True)
                return True

# This lemma is for one fixed orientation, proved from scratch without
# using the reported reflective (9,3) value. If proved, either blue
# extreme pair on K22 is impossible: prepend one end of the pair to an
# oppositely oriented P9 on the other twenty vertices.
f,E=build(20,9,False,False)
if trial(f,E,"independent ordered P9 on K20", seventy:=70,65):
    B[9]=20
del f,E
f,E=build(22,10,True,True)
trial(f,E,"joint rooted all12",max(1,start+268-monotonic()),90)
```
