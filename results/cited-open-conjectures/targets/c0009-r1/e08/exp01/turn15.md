```python
from itertools import combinations
from functools import lru_cache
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
B = {2:3,3:5,4:8,5:10,6:13,7:15,8:18,9:20}
facts = {
    4:[(0,1),(0,2),(5,6)],5:[(7,8)],
    6:[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(8,11),(9,10),(9,11),(10,11)],
    7:[(12,13)],
    8:[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),
       (2,4),(11,16),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    9:[(17,18)]}
pairs = list(combinations(V,2))
p,f = IDPool(),CNF()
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

for x in range(1,n):
    ws=[]
    for h in range(1,n):
        if h!=x:
            w=p.id()
            ws.append(w)
            add(-w,E[0,h]); add(-w,e(h,x))
    add(E[0,x],*ws)
ws=[]
for x,y in combinations(range(1,n),2):
    w=p.id(); ws.append(w)
    add(-w,-E[0,x]); add(-w,-E[0,y]); add(-w,E[x,y])
add(*ws)

I,M,T={},{},{}
for span in range(1,n):
    for i in range(n-span):
        j=i+span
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
                    for u,v in facts[k]: add(m,-e(vs[u],vs[v]))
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

# Shell transfer. With [a,b] the interior, let S be ALL possible
# exterior k-tips on one side. The union of their red neighborhoods
# inside [a,b] avoids a specified (10-k)-path: its first vertex
# could otherwise be joined to a witnessing tip. The complement is
# a common blue neighborhood, so it is a red clique when S is nonempty.
core_nv,core_nc=p.top,len(f.clauses)
shells=0
for a in range(0,9):
    for b in range(13,22):
        for d in (0,1):
            shell=list(range(a)) if d==0 else list(range(b+1,n))
            if not shell: continue
            vs=list(range(b,a-1,-1)) if d==0 else list(range(a,b+1))
            for k in range(1,9):
                t=10-k
                if k==1:
                    tips=[(v,None) for v in shell]
                else:
                    tips=[(v,T[(k,0,v,b+1) if d==0 else (k,1,a-1,v)])
                          for v in shell if ((k,0,v,b+1) if d==0 else (k,1,a-1,v)) in T]
                if not tips or len(vs)<max(t,B[t]-3): continue
                # For a single vertex exterior prefix, using the same
                # outer margin but a smaller interior is redundant.
                if k==1 and ((d==0 and b!=21) or (d==1 and a!=0)): continue
                shells+=1
                eligible=[]
                for h in vs:
                    z=p.id()
                    eligible.append(z)
                    for v,w in tips:
                        add(*([-w] if w else []),e(v,h),z)
                    tail=I.get((t,1-d,a,h) if d==0 else (t,1-d,h,b))
                    if tail: add(-z,-tail)
                cap(eligible,B[t]-1)
                # Critical-subsequence forced colors without enumerating
                # every m-subset: threshold witnesses for three gaps.
                m=B[t]-1
                if t in facts and len(vs)>=m:
                    @lru_cache(None)
                    def marks(i,j,q):
                        if q==0: return ()
                        if q==j-i: return tuple(eligible[i:j])
                        z=p.id()
                        add(*[-x for x in marks(i,j-1,q)],z)
                        add(-eligible[j-1],*[-x for x in marks(i,j-1,q-1)],z)
                        return (z,)
                    for u,v in facts[t]:
                        for du in range(len(vs)-m+1):
                            for dv in range(du,len(vs)-m+1):
                                i,j=u+du,v+dv
                                g=(*marks(0,i,u),eligible[i],*marks(i+1,j,v-u-1),
                                   eligible[j],*marks(j+1,len(vs),m-v-1))
                                add(*[-z for z in g],-e(vs[i],vs[j]))
                    marks.cache_clear()
                if len(vs)<=B[t]+1:
                    # Any blue edge of the complementary set contradicts
                    # every individual nonempty tip witness.
                    for (i,u),(j,v) in combinations(enumerate(vs),2):
                        if k==1:
                            add(eligible[i],eligible[j],-e(u,v))
                        else:
                            # Enough to apply this when some fixed one of
                            # the tips is present; no exclusivity assumed.
                            w=tips[len(tips)//2][1]
                            add(-w,eligible[i],eligible[j],-e(u,v))

print("core",core_nv,core_nc,"shells",shells,"final",p.top,len(f.clauses),flush=True)

def recount(model):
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
            hits[d]+=not any(b(s[i],s[j]) for i,j in zip(o,o[1:]))
    for i,j,h in combinations(V,3):
        triples+=1; tri+=b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(l,r,budget):
    g=CNF(from_clauses=f.clauses)
    for i,j in pairs:
        if j<l or i>=n-r: g.append([-E[i,j]])
    g.append([E[i,l] for i in range(l)])
    g.append([E[n-r-1,j] for j in range(n-r,n)])
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"; g.to_file(str(path))
        with path.open("rb") as fp: ch=hashlib.file_digest(fp,"sha256").hexdigest()
    with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(budget,start+275-monotonic())),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print((l,r),ans,s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(set(s.get_model()))
            return "SAT"
        if ans is None: return "open"
        s.prfile.seek(0)
        ph=hashlib.file_digest(s.prfile,"sha256").hexdigest()
        s.prfile.seek(0)
        with Minisat22(bootstrap_with=g.clauses) as chk:
            bad=not chk.propagate()[0]; cnt=0
            for line in s.prfile:
                if line.startswith(b"d"): continue
                c=list(map(int,line.split()))
                if not c: continue
                assert c.pop()==0
                assert bad or not chk.propagate(assumptions=[-u for u in c])[0],(l,r,cnt+1)
                cnt+=1
                if not c: break
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>start+289:
                    print("INCOMPLETE",l,r,cnt,ch,ph,flush=True)
                    return "unchecked"
            else: assert bad
            print("VERIFIED",l,r,cnt,ch,ph,"elapsed",round(monotonic()-start,2),flush=True)
            return "verified"

for l,r,seconds in [(3,3,60),(7,7,55),(6,8,25),(5,8,30),(4,4,60),(5,5,55)]:
    if monotonic()>start+266: break
    if trial(l,r,seconds)=="SAT": break
```
