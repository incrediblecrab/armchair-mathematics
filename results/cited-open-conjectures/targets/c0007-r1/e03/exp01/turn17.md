```python
from itertools import combinations as C
from collections import Counter
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
import tempfile, gzip, random
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# In case a=19 any red suffix pair has at most twelve common red
# neighbours in P=[18]. If t=|T(P)|=14, exactly twelve starts are
# common red neighbours: each column can hit only one start, and the
# two hits must be distinct. In particular *every* other prefix row
# hits one of the columns. The core U must occupy twelve of the first
# fifteen positions. Test all placements, without fixing d(P) or e(P).
# A positive projection is tested separately for extension to all 25.
start=monotonic()
out=Path(tempfile.mkdtemp(prefix="ap6-core-placement-"))
P=tuple(range(18))
V=tuple(range(20))
allp=tuple(C(V,2))
def neg(x):
    return not x if type(x) is bool else -x

class Gates:
    def __init__(self):
        self.n=0;self.cl=[];self.cache={}
    def new(self):
        self.n+=1;return self.n
    def add(self,*lits):
        z=set()
        for x in lits:
            if type(x) is bool:
                if x:return
            elif -x in z:return
            else:z.add(x)
        self.cl.append(sorted(z,key=lambda x:(abs(x),x)))
    def either(self,x,y):
        if type(x) is bool:return True if x else y
        if type(y) is bool:return True if y else x
        if x==y:return x
        if x==-y:return True
        key=min(x,y),max(x,y)
        if key not in self.cache:
            v=self.new();self.cache[key]=v
            self.add(-x,v);self.add(-y,v);self.add(x,y,-v)
        return self.cache[key]
    def both(self,x,y):
        return neg(self.either(neg(x),neg(y)))
    def bound(self,ls,k,lower=False):
        ls=list(ls);k-=sum(x is True for x in ls)
        vs=[x for x in ls if type(x) is int]
        if lower:k=len(vs)-k;vs=[-x for x in vs]
        if k<0:self.add();return
        if k>=len(vs):return
        enc=CardEnc.atmost(vs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.cl.extend(enc.clauses);self.n=max(self.n,enc.nv)

def ap_scan(g,order,B):
    prev=dict.fromkeys(order,False);starts=dict.fromkeys(order,False)
    for idx,j in enumerate(order):
        s=t=False
        for i in reversed(order[:idx]):
            b=B[i,j]
            g.add(neg(b),neg(t))
            w=g.both(b,prev[i]);v=g.both(b,starts[i]);u=g.both(b,s)
            prev[i]=g.either(prev[i],b);starts[i]=g.either(starts[i],u)
            s=g.either(s,w);t=g.either(t,v)
    return starts

def project(U):
    g=Gates();us=set(U)
    B={(i,j):(False if j>=18 and (i in us or i==18) else g.new()) for i,j in allp}
    S=ap_scan(g,P,B)
    for u in U:g.add(S[u])
    g.bound(S.values(),14,True);g.bound(S.values(),14)
    coreS=ap_scan(g,U,B)
    # 38 edges imply 9 starts by peeling; all thirty ordered 37-edge
    # cores have 9 by the exhaustive catalogue. No 12-core has <37.
    for u in U[:9]:g.add(coreS[u])
    for s in C(U,3):g.add(*(B[p] for p in C(s,2)))
    for s in C(P,4):
        if len(us.intersection(s))<3:g.add(*(B[p] for p in C(s,2)))
    for i in P:
        g.bound([B[min(i,j),max(i,j)] for j in P if i!=j],5,True)
        if i not in us:g.add(B[i,18],B[i,19])
    # Applying these caps to U plus one external vertex is cheap and
    # rules out many rows before their AP constraints have propagated.
    for i in P:
        if i not in us:
            g.bound([B[min(i,j),max(i,j)] for j in U],5)
    for u in U:
        g.bound([B[min(u,v),max(u,v)] for v in U if v!=u],6,True)
    # All rows after U form a blue clique: a red pair among them
    # misses >=7 of the nine core starts, exceeding a blue clique.
    for p in C(range(U[-1]+1,18),2):g.add(B[p])
    ap_scan(g,V,B)
    return g,B

def rup(f,pr):
    with Minisat22() as s:
        dead=False
        for c in f.cl:
            if not s.add_clause(c,no_return=False):
                dead=True;break
        for line in pr:
            a=line.split()
            if not a or a[0]=="d":continue
            assert a[-1]=="0"
            c=list(map(int,a[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:return False
            if not c:return True
            if not dead:dead=not s.add_clause(c,no_return=False)
    return False

def solve(f,name,seconds,conflicts):
    with Glucose4(bootstrap_with=f.cl,with_proof=True) as s:
        s.conf_budget(conflicts)
        tt=Timer(seconds,s.interrupt);tt.start()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:tt.cancel();tt.join()
        if ans is True:return "SAT",set(s.get_model())
        if ans is None:return "unknown",None
        pr=s.get_proof()
    if not rup(f,pr):return "unchecked",None
    data=("\n".join(pr)+"\n").encode()
    with gzip.open(out/(name+".rup.gz"),"wb",compresslevel=1) as w:w.write(data)
    with gzip.open(out/(name+".cnf.gz"),"wt",compresslevel=1) as w:
        w.write(f"p cnf {f.n} {len(f.cl)}\n")
        for c in f.cl:w.write(" ".join(map(str,c))+" 0\n")
    return "checked",sha256(data).hexdigest()

def direct(B,n,k):
    vs=range(n)
    return (sum(all(p not in B for p in C(s,2)) for s in C(vs,k)),
            sum({(x,f),(b,f),(b,e),(c,e),(c,d)}<=B for x,b,c,d,e,f in C(vs,6)))

def full(prefix):
    g=Gates();vv=tuple(range(25))
    B={(i,j):((i>=18) if j==24 else ((i,j) in prefix) if j<18 else g.new())
       for i,j in C(vv,2)}
    ap_scan(g,vv,B)
    for s in C(vv,5):g.add(*(B[p] for p in C(s,2)))
    for s in C(range(18,24),3):g.add(*(B[p] for p in C(s,2)))
    return g,B

places=list(C(range(15),12))
random.Random(192514).shuffle(places)
stat=Counter();extension=Counter();examples=[]
for U in places:
    if monotonic()-start>252:break
    tag="U-"+"-".join(str(x+1) for x in U)
    # If >=6 vertices follow U they form a forbidden blue clique.
    if 17-U[-1]>=6:
        stat["blue clique after core"]+=1;continue
    g,B=project(U)
    state,obj=solve(g,tag,0.64,11000)
    stat[state]+=1
    if state=="checked" and stat[state]<=3:
        print("checked unrestricted-prefix placement",tuple(i+1 for i in U),obj,flush=True)
    if state!="SAT":continue
    blue={p for p,x in B.items() if type(x) is int and x in obj}
    pre={p for p in blue if p[1]<18}
    T={b for b,c,d,e in C(P,4) if {(b,e),(c,e),(c,d)}<=pre}
    common={i for i in P if (i,18) not in blue and (i,19) not in blue}
    assert common==set(U) and len(T)==14 and common<=T
    assert direct(pre,18,4)==(0,0) and direct(blue,20,5)==(0,0)
    if len(examples)<3:
        examples.append((tuple(i+1 for i in U),len(pre),
                         hex(sum(1<<k for k,p in enumerate(allp) if p not in blue))))
        print("verified red-pair projection",examples[-1],flush=True)
    h,D=full(pre)
    st,q=solve(h,tag+"-full",0.6,15000)
    extension[st]+=1
    if st=="SAT":
        B25={p for p,x in D.items() if (x if type(x) is bool else x in q)}
        K,A=direct(B25,25,5)
        mask=hex(sum(1<<k for k,p in enumerate(C(range(25),2)) if p not in B25))
        print("full certificate a=19, red K5 / 53130",K,"blue AP6 / 177100",A,
              "red mask",mask,flush=True)
        assert K==A==0
        break
print("a=19, |T(P)|=14, exact core placement statuses",dict(stat),
      "of",len(places),"unstarted",len(places)-sum(stat.values()),
      "fixed-prefix full checks",dict(extension),"proofs",out,flush=True)
```
