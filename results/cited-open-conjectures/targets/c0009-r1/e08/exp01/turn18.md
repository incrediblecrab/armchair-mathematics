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
pairs = list(combinations(V, 2))
B = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18, 9:20}

# An ordered staircase using u rows and v columns has extremal red
# edge count at most (u-1)*c+(v-1)*r-(u-1)*(v-1) on an r by c
# rectangle, r>=u-1,c>=v-1. Strip the extreme red entry in each
# column when removing a leaf row, or in each row for a leaf column.
# The stripped matrix has one fewer available row/column, and each
# occurrence of the shorter staircase extends by the stripped entry.
# Independently exhaust all 4x4 matrices as a check on the convention.
def small_check():
    r=c=4
    for k in (3,4,5,6,7,8):
        u,v=(k+1)//2,k//2
        paths=[]
        for a in combinations(range(r),u):
            for b in combinations(range(c),v):
                seq=[(0,a[i//2]) if i%2==0 else (1,b[i//2]) for i in range(k)]
                mask=0
                for (d,x),(_,y) in zip(seq,seq[1:]):
                    i,j=(x,y) if d==0 else (y,x)
                    mask |= 1<<(i*c+j)
                paths.append(mask)
        bound=r*c-(r-u+1)*(c-v+1)
        best=max(s.bit_count() for s in range(1<<(r*c))
                 if not any((s&q)==q for q in paths))
        print("4x4 staircase",k,"exact maximum red",best,"bound",bound,flush=True)
        assert best<=bound
small_check()

def build(delta):
    f,p=CNF(),IDPool()
    E={q:p.id() for q in pairs}
    def edge(i,j): return E[min(i,j),max(i,j)]
    def add(*c): f.append(list(c))
    for i,j,h in combinations(V,3):
        add(-E[i,j],-E[i,h],-E[j,h])
    for h in V:
        xs=[edge(h,i) for i in V if i!=h]
        for cls in (CardEnc.atmost(xs,bound=delta,vpool=p,encoding=EncType.seqcounter),
                    CardEnc.atleast(xs,bound=(21+delta-1)//delta,vpool=p,encoding=EncType.seqcounter)):
            f.extend(cls.clauses)
    # Full saturation. The extra disjunction witnesses an edge outside
    # N(0); its ends have distinct common neighbors with 0. No condition
    # on the positions of these four nonzero vertices.
    for i,j in pairs:
        ws=[]
        for h in V:
            if h in (i,j): continue
            z=p.id(); ws.append(z)
            add(-z,edge(i,h)); add(-z,edge(h,j))
        add(E[i,j],*ws)
    ws=[]
    for i,j in combinations(range(1,n),2):
        z=p.id(); ws.append(z)
        add(-z,-E[0,i]); add(-z,-E[0,j]); add(-z,E[i,j])
    add(*ws)

    I,M,D={},{},{}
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
                    z=I[k,d,i,j]=p.id(); m=M[k,d,i,j]=p.id()
                    add(-z,m)
                    if k==10: add(-m)
                    elif span+1>=B[k]: add(m)
                    old=I.get((k,d,a,b))
                    omit=[old] if old else []
                    if old:
                        add(-old,z); add(-M[k,d,c,h],m); add(-M[k,d,a,b],m)
                        add(-m,z,M[k,d,c,h])
                    else: add(-m,z)
                    add(-z,*omit,-E[i,j])
                    if k==2: add(E[i,j],z)
                    else:
                        tail=I[k-1,1-d,c,h]
                        add(E[i,j],-tail,z); add(-z,*omit,tail)
                        add(-z,I[k-1,d,i,j])
                        add(-m,M[k-1,d,i,j]); add(-m,M[k-1,1-d,i,j])
                        if span>=B[k-1]+delta: add(z)
    for i,j in pairs:
        for c in range(i+1,j+1):
            for k in range(2,10):
                if i<c-1 and (k,1,c,j) in M:
                    add(-D[i,c-1],-M[k,1,c,j],M[k+1,0,i,j])
                if c<j and (k,0,i,c-1) in M:
                    add(-D[c,j],-M[k,0,i,c-1],M[k+1,1,i,j])
    for i,j in list(combinations(range(3),2))+list(combinations(range(19,22),2)):
        add(-E[i,j])
    add(D[0,7]); add(D[14,21])

    def thresholds(xs):
        prev={}
        for h,x in enumerate(xs,1):
            cur={}
            for q in range(1,min(h,delta)+1):
                z=cur[q]=p.id()
                a=prev.get(q)
                b=prev.get(q-1)
                if a: add(-a,z)
                add(-x,*([-b] if b else []),z)
                add(-z,*([a] if a else []),x)
                if b: add(-z,*([a] if a else []),b)
            prev=cur
        return prev

    # Apply the staircase bound to EVERY subset of the rows at once.
    # Write d_i for the row's blue degree into the column set, and
    # g=c-v+1. A subset of s rows needs >=(s-u+1)*g blue edges.
    # Taking exactly the deficient rows gives sum_i max(g-d_i,0)
    # <= (u-1)*g. Swapping the two sides gives a second constraint.
    cuts=0
    cache={}
    def counts(v,cols):
        key=(v,tuple(cols))
        if key not in cache:
            cache[key]=thresholds([edge(v,j) for j in cols])
        return cache[key]
    def rectangle(rows,cols,u,v,guard):
        nonlocal cuts
        g=len(cols)-v+1
        if g<=0 or len(rows)<u: return
        cost=[]
        constant=0
        for i in rows:
            tab=counts(i,cols)
            for q in range(1,g+1):
                if q in tab: cost.append(-tab[q])
                else: constant+=1
        cap=(u-1)*g-constant
        if cap>=len(cost): return
        if cap<0:
            add(*guard)
        else:
            cf=CardEnc.atmost(cost,bound=cap,vpool=p,encoding=EncType.totalizer)
            # Guard only the final bound is unnecessary for correctness:
            # guard every generated clause. Unconditional cuts have no guard.
            for c in cf.clauses: add(*guard,*c)
        cuts+=1
    for c in range(6,17):
        L=list(range(c)); R=list(range(c,n))
        rectangle(L,R,5,5,[]); rectangle(R,L,5,5,[])
    # If a k-path is absent from a near-critical interval, its crossing
    # staircase is absent too. Apply at its middle cut. Include odd
    # lengths with the correct side getting the additional vertex.
    for k in (6,7,8,9):
        size=B[k]-1
        for i in range(n-size+1):
            j=i+size-1; c=i+size//2
            L=list(range(i,c)); R=list(range(c,j+1))
            for d in (0,1):
                if k%2==0 and d: continue
                u,v=(k+1)//2,k//2
                if d: u,v=v,u
                guard=[M[k,d,i,j]]
                rectangle(L,R,u,v,guard); rectangle(R,L,v,u,guard)
    print("degree",delta,"rectangle constraints",cuts,"CNF",f.nv,len(f.clauses),flush=True)
    return f,E,D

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

def trial(f,E,units,tag,secs):
    g=CNF(from_clauses=f.clauses+[[z] for z in units])
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"g.cnf"; g.to_file(str(path))
        with path.open("rb") as fp: ch=hashlib.file_digest(fp,"sha256").hexdigest()
    with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
        timer=Timer(max(.1,min(secs,start+273-monotonic())),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print(tag,"status",ans,"conflicts",s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(E,set(s.get_model())); return "SAT"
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
                if not bad and chk.propagate(assumptions=[-u for u in c])[0]:
                    raise RuntimeError(("RUP failure",tag,cnt+1,c))
                cnt+=1
                if not c: break
                if not bad: bad=not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>start+288:
                    print("INCOMPLETE",tag,cnt,ch,ph,flush=True); return "unchecked"
            else: assert bad
            print("VERIFIED",tag,cnt,ch,ph,"elapsed",round(monotonic()-start,2),flush=True)
            return "verified"

f,E,D=build(7)
ans=trial(f,E,[],"all rooted orders, maximum degree <=7",105)
if ans=="open":
    # Separate the possible end profiles without imposing reflection.
    for l,r in [(1,1),(1,0),(0,1),(0,0)]:
        if monotonic()>start+262: break
        units=[D[0,3] if l else -D[0,3],D[18,21] if r else -D[18,21]]
        if trial(f,E,units,("degree<=7, blue in end fours",l,r),32)=="SAT": break
elif ans=="verified" and monotonic()<start+225:
    del f
    f,E,D=build(8)
    trial(f,E,[],"all rooted orders, maximum degree <=8",max(1,start+268-monotonic()))
```
