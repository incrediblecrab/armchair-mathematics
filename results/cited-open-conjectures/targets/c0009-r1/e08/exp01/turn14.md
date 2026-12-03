```python
from itertools import combinations
from time import monotonic
from threading import Timer
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, numpy as np
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

start = monotonic()
n = 22
V = range(n)
pairs = list(combinations(V,2))
E = {q:i for i,q in enumerate(pairs,1)}
def edge(i,j):
    return E[min(i,j),max(i,j)]
B = {2:3,3:5,4:8,5:10,6:13,7:15,8:18,9:20}
facts = {
    4:[(0,1),(0,2),(5,6)],5:[(7,8)],
    6:[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(8,11),(9,10),(9,11),(10,11)],
    7:[(12,13)],
    8:[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),
       (2,4),(11,16),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)],
    9:[(17,18)]}

# Construct literal path clauses once from the definition. After fixing
# the end cliques, extract inclusion-minimal short clauses. These can be
# considerably shorter than the implications for dynamic path states.
subs=np.fromiter((i for s in combinations(V,10) for i in s),np.uint8,
                 count=6466460).reshape(-1,10)
assert subs.shape==(646646,10)
em=np.zeros((n,n),dtype=np.uint8)
for (i,j),v in E.items():
    em[i,j]=em[j,i]=v
t=np.array([0,9,1,8,2,7,3,6,4,5])
P=np.empty((2,len(subs),9),dtype=np.uint8)
for d,o in enumerate([t,9-t]):
    for h in range(9):
        P[d,:,h]=em[subs[:,o[h]],subs[:,o[h+1]]]
del subs
P=P.reshape(-1,9)

def specialize(l,r):
    fixed={E[i,j] for i,j in pairs if j<l or i>=n-r}
    lut=np.arange(232,dtype=np.uint8)
    lut[list(fixed)]=0
    cl=lut[P]
    nn=np.count_nonzero(cl,axis=1)
    minimal=set()
    sizes=[]
    for k in range(1,7):
        a=np.sort(cl[nn==k],axis=1)[:,9-k:]
        if not len(a):
            sizes.append(0)
            continue
        a=np.unique(np.ascontiguousarray(a).view('V%d'%k)).view(np.uint8).reshape(-1,k)
        new=[]
        for row in a.tolist():
            q=tuple(row)
            if not any(s in minimal for j in range(1,k) if sizes[j-1]
                       for s in combinations(q,j)):
                new.append(q)
        minimal.update(new)
        sizes.append(len(new))
    assert not np.any(nn==0)
    return fixed,sorted(minimal,key=lambda q:(len(q),q)),sizes

def build(l,r):
    fixed,short,sizes=specialize(l,r)
    f,p=CNF(),IDPool(start_from=232)
    def add(*c): f.append(list(c))
    for z in sorted(fixed): add(-z)
    add(*[E[i,l] for i in range(l)])
    add(*[E[n-r-1,j] for j in range(n-r,n)])
    for c in short: add(*c)
    for i,j,h in combinations(V,3):
        q=(E[i,j],E[i,h],E[j,h])
        if not fixed.intersection(q): add(*[-x for x in q])
    def cap(xs,b):
        if len(xs)>b:
            f.extend(CardEnc.atmost(xs,bound=b,vpool=p,encoding=EncType.seqcounter).clauses)
    for v in V:
        cap([edge(v,u) for u in V if u!=v and edge(v,u) not in fixed],9)

    # Root saturation and an edge among the nonneighbors of 0; no
    # ordering condition on either of the two common-neighbor witnesses.
    for i in range(1,n):
        ws=[]
        for h in range(1,n):
            if h!=i and E[0,h] not in fixed and edge(h,i) not in fixed:
                w=p.id()
                add(-w,E[0,h]); add(-w,edge(h,i))
                ws.append(w)
        add(E[0,i],*ws)
    ws=[]
    for i,j in combinations(range(1,n),2):
        if E[i,j] in fixed: continue
        z=p.id(); ws.append(z)
        add(-z,-E[0,i]); add(-z,-E[0,j]); add(-z,E[i,j])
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
                    add(-z,T[k-1,d,i,j])
                a,b=(i,j-1) if d==0 else (i+1,j)
                h=I.get((11-k,d,a,b))
                if h: add(-z,-h)
    for (k,d,i,j),z in T.items():
        a,b=(i,j+1) if d==0 else (i-1,j)
        h=T.get((k,d,a,b))
        if h: add(-h,z)

    # Every k-prefix tip in one half of a cut is a nonstart for the
    # corresponding (11-k)-path inside that half.
    for c in range(1,n):
        for d in (0,1):
            vs=list(range(c)) if d==0 else list(range(n-1,c-1,-1))
            for k in range(2,10):
                ts=[(v,T[(k,0,v,c) if d==0 else (k,1,c-1,v)]) for v in vs
                    if ((k,0,v,c) if d==0 else (k,1,c-1,v)) in T]
                cap([z for v,z in ts],B[11-k]-1)
                # Tips in one fixed red clique cannot themselves form
                # a red (11-k)-path. This local cap is sharper.
                for side in (set(range(l)),set(range(n-r,n))):
                    cap([z for v,z in ts if v in side],10-k)
    print("case",l,r,"minimal explicit clauses by length 1..6",sizes,
          "CNF",f.nv,len(f.clauses),flush=True)
    return f

def recount(model):
    blue={ij for ij,z in E.items() if z in model}
    def b(i,j): return (min(i,j),max(i,j)) in blue
    for i,j in pairs:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in V):
            blue.add((i,j))
    print("Saturated BLUE",sorted(blue),flush=True)
    hits=[0,0]; ten=tri=triples=0
    orders=((0,9,1,8,2,7,3,6,4,5),(9,0,8,1,7,2,6,3,5,4))
    for vs in combinations(V,10):
        ten+=1
        for d,o in enumerate(orders):
            hits[d]+=not any(b(vs[a],vs[c]) for a,c in zip(o,o[1:]))
    for i,j,h in combinations(V,3):
        triples+=1; tri+=b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflection triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def trial(l,r,seconds):
    f=build(l,r)
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"
        f.to_file(str(path))
        with path.open("rb") as fp: ch=hashlib.file_digest(fp,"sha256").hexdigest()
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(seconds,start+274-monotonic())),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print((l,r),"status",ans,s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(set(s.get_model()))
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
                if cnt%2048==0 and monotonic()>start+288:
                    print("INCOMPLETE",l,r,cnt,ch,ph,flush=True)
                    return "unchecked"
            else: assert bad
            print("VERIFIED",l,r,"RUP",cnt,"CNF",ch,"proof",ph,
                  "elapsed",round(monotonic()-start,2),flush=True)
            return "verified"

for l,r in [(7,7),(7,6),(7,5),(7,4),(7,3),(6,6),(5,5),(4,4),(3,3)]:
    if monotonic()>start+263: break
    if trial(l,r,32)=="SAT": break
```
