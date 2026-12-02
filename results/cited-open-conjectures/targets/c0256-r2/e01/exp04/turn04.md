```python
from multiprocessing import Process
from time import monotonic
from itertools import combinations_with_replacement
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# New interval-specific cuts. Write O for the occupied odd residues and
# L=N/2. Translation by 24h loses at most 12|h| points of O: on each of
# 12 rows, only the first occupied point can lack its predecessor by 24.
# In a first counterexample |O|>5L/8 and the even section has >L/2 points.
#
# (i) If an even y is occupied, some occupied even x has x+y occupied.
# Thus O intersect (O-y) is disjoint from its translate by x. Its size
# is <=L/2. This rules out y near zero along the 24-step progression.
#
# (ii) If y,2y are occupied, the sequence along +y on odds avoids 111.
# A t-window has at most ceil(2t/3) ones; if the same window *cyclically*
# avoids 111, at most b=floor(2t/3). A failed wrap can occur only if
# one of the first two positions is occupied but its +ty copy is not.
# At most 2|O\(O-ty)| starting positions can fail. Thus
# t|O| <= bL + 2|O\(O-ty)| (also t=1, by the same two comparisons).
# We use t>=2 below; (i) is stronger than needed at t=1.
def abs24(N,z):
    # Minimum attainable |24h| for 24h congruent to z mod N.
    if z%8:
        return None
    m=N//8
    h=(z//8*pow(3,-1,m))%m
    return 24*min(h,m-h)

def run(N,d,engine):
    H=N//d
    q=24//d
    mask=H-1
    target=5*N//8+1
    maxodd=(N-1)//3
    L=N//2
    P=IDPool(start_from=H+1)
    S=Solver(name=engine)
    S.add_clause([-1])
    def atleast(v,k):
        if k<=0:
            return
        if engine=="minicard":
            S.add_atmost([-a for a in v],len(v)-k)
        else:
            S.append_formula(CardEnc.atleast(v,bound=k,vpool=P,
                                encoding=EncType.kmtotalizer).clauses)
    for step,lb in ((2,target-maxodd),(4,N//8+1),(8,target-maxodd-N//4)):
        if step>=d:
            atleast(list(range(1,H+1,step//d)),lb)
    for r in range(q):
        row=list(range(r+1,H+1,q))
        p=row[0]
        for j in range(1,len(row)-1):
            t=P.id()
            S.append_formula([[-p,row[j],-row[j+1]],[-p,t],
                              [-row[j],t],[-t,p,row[j]]])
            p=t
    unary=set()
    pairs=set()
    for a in range(1,H):
        y=d*a
        D=abs24(N,y)
        if D is not None and 4*D<=L: # |O|-D/2 > L/2
            unary.add(a)
            S.add_clause([-a-1])
        for t in (2,4,5,7,8,10,13,16):
            D=abs24(N,t*y)
            if D is not None and 8*D <= (5*t-8*(2*t//3))*L:
                b=(2*a)&mask
                pairs.add(a)
                S.add_clause([-a-1,-b-1])
                break
    edges=set()
    def cube(x,y,z):
        g=(x,y,z,(x+y)&mask,(x+z)&mask,(y+z)&mask,(x+y+z)&mask)
        if 0 in g or any(a in unary for a in g):
            return
        if any(a in pairs and ((2*a)&mask) in g for a in g):
            return
        # The extreme points of each interval suffice.
        lo={}
        hi={}
        for a in g:
            r=a%q
            if r not in lo:
                lo[r]=hi[r]=a
            else:
                lo[r]=min(lo[r],a)
                hi[r]=max(hi[r],a)
        f=tuple(sorted(set(lo.values())|set(hi.values())))
        if f not in edges:
            edges.add(f)
            S.add_clause([-a-1 for a in f])
    # Seed with strategically spaced genuine cubes, not H^2 Python
    # clauses. Refine using complete bitset intersection on every model.
    grid=sorted({a for j in range(32) for a in
                 range(max(1,j*H//32-3),min(H,j*H//32+4))})
    for x in range(1,H):
        if x not in unary and x not in pairs:
            for y in grid:
                cube(x,x,y)
    for x in grid:
        for y in grid:
            cube(x,y,y)
    print("ready",N,d,engine,"unary",len(unary),"pair",len(pairs),
          "seeds",len(edges),flush=True)
    full=(1<<H)-1
    it=0
    while S.solve():
        A={i-1 for i in S.get_model() if 1<=i<=H}
        B=sum(1<<a for a in A)
        sh=[((B>>a)|(B<<(H-a)))&full for a in range(H)]
        old=len(edges)
        for x,y in combinations_with_replacement(sorted(A),2):
            s=(x+y)&mask
            if s not in A:
                continue
            w=B&sh[x]&sh[y]&sh[s]&(-(1<<y))
            if w:
                cube(x,y,(w&-w).bit_length()-1)
                cube(x,y,w.bit_length()-1)
            if len(edges)-old>=700:
                break
        if len(edges)==old:
            # Independent exact check, including repeated generators.
            assert not any(B&sh[x]&sh[y]&sh[(x+y)&mask]
                           for x,y in combinations_with_replacement(A,2)
                           if (x+y)&mask in A)
            ends=[]
            for r in range(q):
                v=[t for t,a in enumerate(range(r,H,q)) if a in A]
                assert not v or len(v)==v[-1]-v[0]+1
                ends.append((v[0],v[-1]+1) if v else (0,0))
            print("projection feasible",N,d,"size",len(A),
                  "cube witnesses",0,"ends",ends,flush=True)
            return
        it+=1
    print("PARENT EXCLUDED",N,"section",d,"engine",engine,
          "edges",len(edges),"refinements",it,flush=True)
    raise SystemExit(10)

end=monotonic()+276
for N in (2048,4096,8192,16384):
    win=False
    for d,engine,secs in ((4,"cadical195",23),(2,"cadical195",91),
                           (2,"minicard",63),(4,"minicard",22)):
        tm=min(secs,end-monotonic())
        if tm<2:
            break
        p=Process(target=run,args=(N,d,engine))
        p.start()
        p.join(tm)
        if p.is_alive():
            p.terminate()
            p.join()
            print("UNKNOWN",N,d,engine,flush=True)
        elif p.exitcode==10:
            win=True
            break
        elif p.exitcode!=0:
            print("worker error",p.exitcode,flush=True)
            break
    if not win:
        break
```
