```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
from random import Random
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start=monotonic()
rng=Random(42216)
T=10**8
seed25=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
seed18=0x10b6fbcd7d6eb15febc2bf3cc0bcff79fdf9c0
steps=((0,5),(1,5),(1,4),(2,4),(2,3))

# Saturate BLUE, not red. Recolouring red edges blue cannot create a red
# clique. Thus some globally blue-maximal avoider exists whenever any
# avoider exists, although its maximum pivot may change (18 down to 17).
# For every pair, test all FIVE positions it could occupy in a path after
# painting it blue. Prefix and suffix use disjoint vertices: prefix vertices
# are strictly outside the pair, suffix vertices are strictly inside it.
def build(n,k,d,emax,pivotcuts):
    V=range(n); es=list(C(V,2)); B={e:i+1 for i,e in enumerate(es)}
    nv=len(es); F=[]; cache={}
    def new():
        nonlocal nv
        nv+=1
        return nv
    def add(*c):
        if T not in c:F.append([x for x in c if x!=-T])
    def AND(x,y):
        if -T in (x,y) or x==-y:return -T
        if x==T or x==y:return y
        if y==T:return x
        ky=tuple(sorted((x,y)))
        if ky not in cache:
            z=new();cache[ky]=z
            add(x,-z);add(y,-z);add(-x,-y,z)
        return cache[ky]
    def OR(x,y):return -AND(-x,-y)
    def bound(xs,b,lower=False,guard=T):
        nonlocal nv
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        if lower:ys,b=[-x for x in ys],len(ys)-b
        if b<0:add(-guard)
        elif b==0:
            for x in ys:add(-guard,-x)
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            for c in cc.clauses:add(-guard,*c)
    def blue(i,j):return B[min(i,j),max(i,j)]
    def sweep(prev,col,increasing):
        nxt={}
        for i in V:
            seq=list(range(i)) if col else list(range(i+1,n))
            acc=-T
            for h in seq if increasing else reversed(seq):
                e=(h,i) if col else (i,h)
                nxt[e]=acc
                acc=OR(acc,AND(prev[e],B[e]))
        return nxt
    out=[dict.fromkeys(es,T)]
    for s in range(1,5):out.append(sweep(out[-1],s%2==1,s%2==1))
    inner=[None]*4+[dict.fromkeys(es,T)]
    for s in range(3,-1,-1):inner[s]=sweep(inner[s+1],s%2==0,s%2==1)
    for e in es:
        why=[AND(out[s][e],inner[s][e]) for s in range(5)]
        for x in why:add(-B[e],-x)
        add(B[e],*why)
    for q in C(V,k):add(*(B[e] for e in C(q,2)))
    cap=4*n-10
    bmin=n-1-d
    # Allocate the tiny edge slack through a single four-pass outer peel.
    # This measures the ACTUAL blue edge count on an AP-free graph.
    misses=[];board=B
    for s in range(4):
        nxt={}
        for i in V:
            seq=range(i) if s%2==0 else range(n-1,i,-1)
            acc=-T
            for j in seq:
                e=tuple(sorted((i,j)))
                nxt[e]=AND(board[e],acc)
                acc=OR(acc,board[e])
            lo=(s+1)//2;hi=n-s//2
            active=(lo<i<hi if s%2==0 else lo<=i<hi-1)
            if active:misses.append(-acc)
            else:add(-acc)
        board=nxt
    for x in board.values():add(-x)
    assert len(misses)==cap
    bound(misses,emax-(len(es)-cap))
    excess=[]; roots=[]
    spare=n*d-2*(len(es)-cap)
    for i in V:
        xs=[blue(i,h) for h in V if h!=i]
        bound(xs,bmin,True)
        with ITotalizer(lits=xs,ubound=min(len(xs)-1,bmin+max(1,min(5,spare))),
                        top_id=nv) as tot:
            F.extend(tot.cnf.clauses);nv=tot.top_id
            root=new()
            add(-root,-tot.rhs[bmin])
            roots.append(root)
            if spare<=5:
                excess+=tot.rhs[bmin:bmin+spare]
                add(-tot.rhs[bmin+spare])
    add(*(roots[:spare+1] if spare<len(roots) else roots))
    if spare<=5:bound(excess,spare)
    if pivotcuts:
        # Activate any one maximum-position branch; all pivot ranks allowed.
        # Pair and triangle upper bounds follow from the smaller Ramsey cases.
        for p,root in enumerate(roots):
            if spare<n and p>spare:continue
            for i in V:
                if i==p:continue
                both=[AND(-blue(p,h),-blue(i,h)) for h in V if h not in (p,i)]
                bound(both,12,guard=AND(root,-blue(p,i)))
    return F,nv,es,roots

def inspect(n,k,m,satcheck=False):
    es=list(C(range(n),2))
    E={q:i for i,q in enumerate(es)}
    R={q for i,q in enumerate(es) if m>>i&1}
    K=sum(all(e in R for e in C(q,2)) for q in C(range(n),k))
    P=0;covered=set()
    for q in C(range(n),6):
        red=[(q[i],q[j]) for i,j in steps if (q[i],q[j]) in R]
        if not red:P+=1
        if len(red)==1:covered.add(red[0])
    if satcheck:assert covered==R
    return K,P,[sum(i in e for e in R) for i in range(n)],sum(1<<E[e] for e in R-covered)

def saturate(n,k,m):
    K,P,_,free=inspect(n,k,m)
    assert K==P==0
    while free:
        choices=[j for j in range(n*(n-1)//2) if free>>j&1]
        m^=1<<rng.choice(choices)
        K,P,_,free=inspect(n,k,m)
        assert K==P==0
    return m

def rup(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            assert w[-1]=='0'
            q=list(map(int,w[:-1]))
            assert not s.propagate(assumptions=[-x for x in q])[0],(ct,q)
            s.add_clause(q);ct+=1
        assert not s.propagate()[0]
    return ct

m=saturate(18,4,seed18)
K,P,D,free=inspect(18,4,m,True)
F,nv,es,roots=build(18,4,max(D),m.bit_count(),False)
with Solver(name='m22',bootstrap_with=F) as s:
    assert s.solve(assumptions=[-i if m>>(i-1)&1 else i for i in range(1,len(es)+1)])
print("saturated 18 certificate",hex(m),m.bit_count(),K,P,"max degree",max(D),flush=True)

# The six seed deletions are true avoiders, but not necessarily saturated.
# Their saturation spectra supply alternative initial phases for 25 vertices.
es25=list(C(range(25),2)); idx25={q:i for i,q in enumerate(es25)}
initial=[seed25]
for drop in (0,2,4,5,10,14):
    keep=[i for i in range(25) if i!=drop]
    es24=list(C(range(24),2))
    sm=sum(1<<i for i,(u,v) in enumerate(es24) if seed25>>idx25[keep[u],keep[v]]&1)
    spectra=Counter()
    for t in range(3):
        z=saturate(24,5,sm)
        spectra[z.bit_count()]+=1
        zz=seed25
        for i,(u,v) in enumerate(es24):
            j=idx25[keep[u],keep[v]]
            if (zz>>j^z>>i)&1:zz^=1<<j
        initial.append(zz)
    print("deleted",drop,"24 maximal-blue red-edge histogram",sorted(spectra.items()),flush=True)

found=False
for d,emax,cuts,engine,budget in ((17,212,True,'cadical195',180000),
                                  (18,214,False,'cadical195',200000),
                                  (17,210,False,'g4',120000),
                                  (18,210,False,'g4',150000),
                                  (18,214,True,'m22',140000)):
    if monotonic()-start>225:break
    F,nv,es,roots=build(25,5,d,emax,cuts)
    try:s=Solver(name=engine,bootstrap_with=F,with_proof=(engine=='g4'))
    except Exception as ex:
        if type(ex).__name__!='NoSuchSolverError':raise
        engine='g4';s=Solver(name=engine,bootstrap_with=F,with_proof=True)
    with s:
        m=rng.choice(initial)
        s.set_phases([-i if m>>(i-1)&1 else i for i in range(1,301)])
        s.conf_budget(budget)
        ans=s.solve_limited()
        print("maximal blue branch",d,emax,cuts,engine,"size",nv,len(F),
              "result",ans,"conflicts",s.accum_stats()['conflicts'],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos=set(s.get_model())
            z=sum(1<<i for i in range(300) if i+1 not in pos)
            K,P,D,_=inspect(25,5,z,True)
            assert K==P==0 and max(D)==d
            print("25 CERT",hex(z),"red edges",z.bit_count(),"all target counts",K,P,"degrees",D,flush=True)
            found=True;break
        if ans is False and engine=='g4':
            print("checked saturated branch RUP additions",rup(F,s.get_proof()),flush=True)
```
