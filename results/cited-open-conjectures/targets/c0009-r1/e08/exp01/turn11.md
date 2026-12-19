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

# Finish the missing proof, rather than spending another target run
# assuming that a solver's unverified UNSAT result is a lemma.
start = monotonic()
n, K = 20, 9
V = range(n)
B = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18}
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
f,p = CNF(),IDPool()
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
                if k==K and d==0: add(-m)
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
            if h and d==(k-1)%2: add(-z,-h)
for (k,d,i,j),z in T.items():
    a,b=(i,j+1) if d==0 else (i-1,j)
    h=T.get((k,d,a,b))
    if h: add(-h,z)
for i,j in pairs:
    if j-i<3: continue
    for d in (0,1):
        for k in range(2,K-1):
            if d!=(k-1)%2: continue
            m=M.get((K-k,1-d,i+1,j-1))
            if not m: continue
            vs=range(i+1) if d==0 else range(j,n)
            tips=[(v,T[(k,d,v,j) if d==0 else (k,d,i,v)]) for v in vs
                  if ((k,d,v,j) if d==0 else (k,d,i,v)) in T]
            for (u,s),(v,t) in combinations(tips,2):
                add(-m,-s,-t,-e(u,v))

for d in (0,1):
    for r in V:
        vs=list(range(r+1)) if d==0 else list(range(n-1,r-1,-1))
        for k,size in B.items():
            if k>=K or len(vs)<size: continue
            zs=[I.get((k,d,min(v,r),max(v,r))) for v in vs]
            f.extend(CardEnc.atleast([z for z in zs if z],bound=len(vs)-size+1,
                                     vpool=p,encoding=EncType.seqcounter).clauses)
        for (k,size),red in facts.items():
            if k>K or len(vs)<size or len(vs)-size>2: continue
            for ss in combinations(vs,size):
                guards=[] if k==K and d==0 else [
                    I[k,d,min(v,r),max(v,r)] for v in ss if abs(v-r)+1>=k]
                for a,b in red: add(*guards,-e(ss[a],ss[b]))
for v in V:
    f.extend(CardEnc.atmost([e(v,u) for u in V if u!=v],bound=K-1,
                            vpool=p,encoding=EncType.seqcounter).clauses)
add(-D[0,2])

with TemporaryDirectory() as tmp:
    path=Path(tmp)/"ordered9-hard.cnf"
    f.to_file(str(path))
    with path.open("rb") as fp:
        ch=hashlib.file_digest(fp,"sha256").hexdigest()
    print("ordered P9/K20, first triple red:",f.nv,len(f.clauses),ch,flush=True)
    assert ch=="2e08da4fb73f34834b44dcca4e7c254bece2d0e2a7d1c153e452af33324064fa"
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        timer=Timer(85,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("SAT status",ans,"elapsed",round(monotonic()-start,2),flush=True)
        if ans is False:
            s.prfile.seek(0)
            ph=hashlib.file_digest(s.prfile,"sha256").hexdigest()
            print("DRUP sha256",ph,flush=True)
            s.prfile.seek(0)
            with Minisat22(bootstrap_with=CNF(from_file=str(path)).clauses) as chk:
                prop,insert=chk.propagate,chk.add_clause
                bad=not prop()[0]
                cnt=0
                done=False
                for line in s.prfile:
                    if line[:1]==b"d": continue
                    c=list(map(int,line.split()))
                    if not c: continue
                    assert c.pop()==0
                    if not bad and prop(assumptions=[-u for u in c])[0]:
                        raise ValueError(("not RUP",cnt+1,c))
                    cnt+=1
                    if not c:
                        done=True
                        break
                    if not bad: bad=not insert(c,no_return=False)
                    if cnt%100000==0:
                        print("RUP additions checked",cnt,"elapsed",round(monotonic()-start,2),flush=True)
                assert done or bad
                print("Verified contradiction:",cnt,"additions; elapsed",
                      round(monotonic()-start,2),flush=True)
                print("With the complementary 12,243-addition proof from turn 10,"
                      " every triangle-free blue K20 has a red P9 in each specified"
                      " orientation (reverse the order for the second assertion).",flush=True)
                print("K22 consequence: both extreme pairs must be red. A blue"
                      " extreme pair prepends one endpoint to an oppositely oriented"
                      " P9 on the other 20, since its start cannot be blue to both."
                      " With turn 10's three verified RR branches, the only"
                      " remaining target case has red cliques on {0,1,2} and"
                      " {19,20,21}; all 12 rooted C5 orders remain allowed.",flush=True)
```
