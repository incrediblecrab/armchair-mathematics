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
B = {1:1, 2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18, 9:20}
facts = {
    4:[(0,1),(0,2),(5,6)], 5:[(7,8)],
    6:[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(8,11),(9,10),(9,11),(10,11)],
    7:[(12,13)],
    8:[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),
       (2,4),(11,16),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    9:[(17,18)]}
p, f = IDPool(), CNF()
pairs = list(combinations(V,2))
E = {q:p.id() for q in pairs}
def e(i,j): return E[min(i,j),max(i,j)]
def add(*c): f.append(list(c))
def cap(xs,b):
    if len(xs)>b:
        f.extend(CardEnc.atmost(xs,bound=b,vpool=p,encoding=EncType.seqcounter).clauses)
for i,j,h in combinations(V,3):
    add(-E[i,j],-E[i,h],-E[j,h])
for i in V:
    cap([e(i,j) for j in V if i!=j],9)

# Root saturation plus a blue edge outside N(0) projects the existential
# rooted five-cycle without fixing any of its four positions.
for i in range(1,n):
    ws=[]
    for h in range(1,n):
        if h!=i:
            w=p.id()
            ws.append(w)
            add(-w,E[0,h])
            add(-w,e(i,h))
    add(E[0,i],*ws)
ws=[]
for i,j in combinations(range(1,n),2):
    w=p.id()
    ws.append(w)
    add(-w,-E[0,i])
    add(-w,-E[0,j])
    add(-w,E[i,j])
add(*ws)

I,M,D,T={},{},{},{}
for span in range(1,n):
    for i in range(n-span):
        j=i+span
        z=D[i,j]=p.id()
        terms=[E[i,j]]+([D[i+1,j],D[i,j-1]] if span>1 else [])
        for h in terms: add(-h,z)
        add(-z,*terms)
        if span>=9: add(z)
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
                    add(-z,I[k-1,d,i,j])
                    add(-m,M[k-1,d,i,j])
                    add(-m,M[k-1,1-d,i,j])
                if k in facts and span+1==B[k]-1:
                    vs=list(range(i,j+1))[::1 if d==0 else -1]
                    for a,b in facts[k]: add(m,-e(vs[a],vs[b]))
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
                add(-z,T[k-1,d,i,j])
            a,b=(i,j-1) if d==0 else (i+1,j)
            h=I.get((11-k,d,a,b))
            if h: add(-z,-h)
for (k,d,i,j),z in T.items():
    a,b=(i,j+1) if d==0 else (i-1,j)
    h=T.get((k,d,a,b))
    if h: add(-h,z)

# Count common red neighbors strictly on the inward side of an ordered
# tuple A. With s=|A|, take the s largest common red neighbors and
# alternate them with A, starting on the right. This 2s-prefix ends at
# max(A). A right-starting (10-2s)-path among the remaining common
# neighbors completes it. For s=5 the complete bipartite graph suffices.
# Consequently the exact safe caps used here are 18,14,10,6,4.
caps = {s:s+B[10-2*s]-1 if s<5 else 4 for s in range(1,6)}
assert list(caps.values())==[18,14,10,6,4]
for d in (0,1):
    vs=list(V)[::1 if d==0 else -1]
    marks={}
    for s in range(1,6):
        for aa in combinations(range(7),s):
            A=tuple(vs[t] for t in aa)
            rest=vs[aa[-1]+1:]
            if len(rest)<=caps[s]: continue
            row=[]
            for h in rest:
                if s==1:
                    z=-e(A[0],h)
                else:
                    z=p.id()
                    # A prefix may have been skipped when it did not
                    # need a cap; fall back to the literal conjunction.
                    old=marks.get((A[:-1],h))
                    cond=[old,-e(A[-1],h)] if old else [-e(v,h) for v in A]
                    add(*[-x for x in cond],z)
                marks[A,h]=z
                row.append(z)
            cap(row,caps[s])

# Red-neighbor transfer at a single outer vertex also applies inside a
# prefix/suffix join, not just at a host boundary.
for v in V:
    for d in (0,1):
        side=list(range(v+1,n)) if d==0 else list(range(v-1,-1,-1))
        prev={}
        for idx,h in enumerate(side,1):
            cur={}
            i,j=sorted((v,h))
            for q in range(1,min(20,idx)+1):
                z=cur[q]=p.id()
                if q in prev: add(-prev[q],z)
                add(e(v,h),*([-prev[q-1]] if q>1 else []),z)
            for k,need in B.items():
                if need in cur: add(-cur[need],I[k+1,d,i,j])
                t=T.get((10-k,d,i,j))
                if t and need in prev: add(-t,-prev[need])
            prev=cur

# The only open case after turn 11 has both end triples red.
add(-D[0,2])
add(-D[19,21])
# If an end nine-clique existed, its outermost vertex would have to be
# blue to all 13 vertices beyond it (prepend to its direct red P9).
# That contradicts the degree cap. No blue nine-clique is assumed.
add(D[0,8])
add(D[13,21])

def recount(model):
    blue={ij for ij,z in E.items() if z in model}
    def b(i,j): return (min(i,j),max(i,j)) in blue
    for i,j in pairs:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in V):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    t=(0,9,1,8,2,7,3,6,4,5)
    orders=(t,tuple(9-i for i in t))
    hits=[0,0]
    ten=tri=triples=0
    for vs in combinations(V,10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(vs[a],vs[c]) for a,c in zip(o,o[1:]))
    for i,j,h in combinations(V,3):
        triples+=1
        tri+=b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(tag,units,secs,cksecs):
    g=CNF(from_clauses=f.clauses+[[z] for z in units])
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"
        g.to_file(str(path))
        with path.open("rb") as fp:
            ch=hashlib.file_digest(fp,"sha256").hexdigest()
    with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(secs,start+277-monotonic())),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,"status",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(set(s.get_model()))
            return "SAT"
        if ans is None: return "open"
        s.prfile.seek(0)
        ph=hashlib.file_digest(s.prfile,"sha256").hexdigest()
        s.prfile.seek(0)
        until=min(start+290,monotonic()+cksecs)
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
                if not c: break
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>until:
                    print("unchecked",tag,cnt,ch,ph,flush=True)
                    return "unchecked"
            else: assert bad
            print("VERIFIED",tag,"RUP",cnt,"CNF",ch,"proof",ph,flush=True)
            return "verified"

# First try broad rectangles of exact end-clique lengths. Exclude an
# entire rectangle with one proof rather than spending equal time on
# all 36 singleton choices. The two sides are never identified.
def units(a,b,c,d):
    return [-D[0,a-1],D[0,b],-D[n-c,n-1],D[n-1-d,n-1]]
rects=[(7,8,3,8),(3,6,7,8),(5,6,5,6),(3,4,5,6),(5,6,3,4),(3,4,3,4)]
print("Rooted all12 base",f.nv,len(f.clauses),"red common-neighbor caps",caps,flush=True)
todo=[]
for R in rects:
    if monotonic()>start+268: break
    ans=trial(R,units(*R),15,24)
    if ans=="SAT": break
    if ans!="verified": todo.append(R)
else:
    for a,b,c,d in todo:
        for l,r in ((i,j) for i in range(b,a-1,-1) for j in range(d,c-1,-1)):
            if monotonic()>start+270: break
            ans=trial(("exact",l,r),units(l,l,r,r),4,9)
            if ans=="SAT": raise SystemExit
        if monotonic()>start+270: break
```
