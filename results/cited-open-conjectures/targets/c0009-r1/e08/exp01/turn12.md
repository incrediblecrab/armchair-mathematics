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
B = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18, 9:20}
# Ordered, one-orientation results independently checked in turns 3,6,9,10,11.
red = {
    4:[(0,1),(0,2),(5,6)],
    5:[(7,8)],
    6:[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(8,11),(9,10),(9,11),(10,11)],
    7:[(12,13)],
    8:[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),
       (2,4),(11,16),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    9:[(17,18)]
}
p,f = IDPool(),CNF()
pairs = list(combinations(V,2))
E = {q:p.id() for q in pairs}
def edge(i,j):
    return E[min(i,j),max(i,j)]
def add(*c):
    f.append(list(c))
for i,j,h in combinations(V,3):
    add(-E[i,j],-E[i,h],-E[j,h])
for i in V:
    f.extend(CardEnc.atmost([edge(i,j) for j in V if i!=j],bound=9,
                            vpool=p,encoding=EncType.seqcounter).clauses)
# After saturation all red pairs have witnesses. Use those at either
# extreme and within the known end cliques. This restriction is lossless.
for i,j in pairs:
    if i!=0 and j!=21 and not (j<=3 or i>=18):
        continue
    ws=[]
    for h in V:
        if h not in (i,j):
            w=p.id()
            ws.append(w)
            add(-w,edge(i,h))
            add(-w,edge(j,h))
    add(E[i,j],*ws)
ws=[]
for i,j in combinations(range(1,n),2):
    z=p.id()
    ws.append(z)
    add(-z,-E[0,i])
    add(-z,-E[0,j])
    add(-z,E[i,j])
add(*ws)  # Projected rooted C5, with all four positions free.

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
                if k in B and span+1>=B[k]: add(m)
                old=I.get((k,d,a,b))
                omit=[old] if old else []
                if old:
                    add(-old,z)
                    add(-M[k,d,c,h],m)
                    add(-M[k,d,a,b],m)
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
                if k in red and span+1==B[k]-1:
                    vs=list(range(i,j+1))[::1 if d==0 else -1]
                    for u,v in red[k]: add(m,-edge(vs[u],vs[v]))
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
            if k==2:
                add(E[i,j],z)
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

# For any cut, length-k prefix tips on the same side, read from outside
# toward the cut, avoid the direct P_(11-k): otherwise take the exterior
# path ending at its first tip and append the other 10-k vertices. Its
# opposite-side vertices are all beyond the cut. Transfer the ordered
# rank-profile lemmas to these (not necessarily consecutive) sets.
def forbidden_set(vs,zs,t):
    length=len(vs)
    if length>=B[t]:
        f.extend(CardEnc.atmost(zs,bound=B[t]-1,vpool=p,encoding=EncType.seqcounter).clauses)
    if t<=4:
        zig=[h//2 if h%2==0 else t-1-h//2 for h in range(t)]
        for sub in combinations(range(length),t):
            add(*[-zs[h] for h in sub],
                *[edge(vs[sub[a]],vs[sub[b]]) for a,b in zip(zig,zig[1:])])
    m=B[t]-1
    if t not in red or length<m:
        return

    @lru_cache(None)
    def marks(lo,hi,q):
        # A conjunction of the returned literals is forced by >=q marks
        # on [lo,hi). For proper thresholds this is one auxiliary literal.
        if q==0: return ()
        if hi-lo==q: return tuple(zs[lo:hi])
        assert 0<q<hi-lo
        z=p.id()
        add(*[-h for h in marks(lo,hi-1,q)],z)
        add(-zs[hi-1],*[-h for h in marks(lo,hi-1,q-1)],z)
        return (z,)
    for a,b in red[t]:
        slack=length-m
        for da in range(slack+1):
            for db in range(da,slack+1):
                i,j=a+da,b+db
                cond=(*marks(0,i,a),zs[i],*marks(i+1,j,b-a-1),
                      zs[j],*marks(j+1,length,m-1-b))
                add(*[-h for h in cond],-edge(vs[i],vs[j]))
    marks.cache_clear()

for c in range(1,n):
    for d in (0,1):
        vs=list(range(c)) if d==0 else list(range(n-1,c-1,-1))
        for k in range(2,10):
            tips=[(v,T[(k,0,v,c) if d==0 else (k,1,c-1,v)]) for v in vs
                  if ((k,0,v,c) if d==0 else (k,1,c-1,v)) in T]
            if tips:
                vertices,indicators=map(list,zip(*tips))
                forbidden_set(vertices,indicators,11-k)

# Likewise the nonstarts of an inward k-path avoid that orientation.
# Include the structurally impossible starts as constant true nonstarts.
one=p.id()
add(one)
for d in (0,1):
    for r in V:
        vs=list(range(r+1)) if d==0 else list(range(n-1,r-1,-1))
        for k in range(4,10):
            if len(vs)<B[k]-1: continue
            zs=[-I[k,d,min(v,r),max(v,r)] if abs(v-r)+1>=k else one for v in vs]
            # Limit auxiliary size for very noncritical windows. Cardinality
            # alone still bounds the number of nonstarts in these windows.
            if len(vs)<=B[k]+1:
                forbidden_set(vs,zs,k)
            else:
                elig=[-z for z in zs if z!=one]
                f.extend(CardEnc.atleast(elig,bound=len(vs)-B[k]+1,vpool=p,
                                         encoding=EncType.seqcounter).clauses)

for q in list(combinations(range(3),2))+list(combinations(range(19,22),2)):
    add(-E[q])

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

def trial(l,r,budget,check):
    tag=("blue present in first/last four",l,r)
    g=CNF(from_clauses=f.clauses+[[D[0,3] if l else -D[0,3]],
                                   [D[18,21] if r else -D[18,21]]])
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"
        g.to_file(str(path))
        with path.open("rb") as fp:
            print(tag,"CNF",g.nv,len(g.clauses),hashlib.file_digest(fp,"sha256").hexdigest(),flush=True)
    with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
        timer=Timer(max(.2,min(budget,start+275-monotonic())),s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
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
        print("proof",hashlib.file_digest(s.prfile,"sha256").hexdigest(),flush=True)
        s.prfile.seek(0)
        until=min(start+289,monotonic()+check)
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
                    print(tag,"verified through empty",cnt,"elapsed",round(monotonic()-start,2),flush=True)
                    return "verified"
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>until:
                    print(tag,"RUP incomplete",cnt,flush=True)
                    return "unchecked"
            assert bad
            print(tag,"verified at root",cnt,flush=True)
            return "verified"

for idx,(l,r) in enumerate(((1,1),(1,0),(0,1),(0,0))):
    left=start+280-monotonic()
    if left<8: break
    ans=trial(l,r,min(55 if idx<3 else 95,left-4),min(60,left))
    if ans=="SAT": break
```
