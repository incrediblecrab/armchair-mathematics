```python
from itertools import combinations as C
from collections import Counter
from hashlib import sha256
from pathlib import Path
from threading import Timer
from time import monotonic
import gzip, tempfile
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Finish the |T|=14 branch of a=19, then drop |T|=14 and test the
# stronger obstruction: can any red suffix pair miss twelve common
# AP4 starts? Because a thirteenth common red neighbour would force
# a red triangle, every other prefix vertex must hit the pair.
start = monotonic()
out = Path(tempfile.mkdtemp(prefix="ap6-common-starts-"))
P = tuple(range(18))
V = tuple(range(20))
pairs = tuple(C(V,2))

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.n=0; self.cl=[]; self.cache={}
    def new(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        ls=set()
        for x in xs:
            if type(x) is bool:
                if x:return
            elif -x in ls:return
            else:ls.add(x)
        self.cl.append(sorted(ls,key=lambda x:(abs(x),x)))
    def either(self,x,y):
        if type(x) is bool:return True if x else y
        if type(y) is bool:return True if y else x
        if x==y:return x
        if x==-y:return True
        key=min(x,y),max(x,y)
        if key not in self.cache:
            v=self.new(); self.cache[key]=v
            self.add(-x,v);self.add(-y,v);self.add(x,y,-v)
        return self.cache[key]
    def both(self,x,y):
        return neg(self.either(neg(x),neg(y)))
    def card(self,lits,bound,lower=False):
        ls=list(lits);bound-=sum(x is True for x in ls)
        vs=[x for x in ls if type(x) is int]
        if lower:vs=[-x for x in vs];bound=len(vs)-bound
        if bound<0:self.add();return
        if bound>=len(vs):return
        enc=CardEnc.atmost(vs,bound,top_id=self.n,encoding=EncType.seqcounter)
        self.cl+=enc.clauses;self.n=max(self.n,enc.nv)

def ap(g,U,B):
    two=dict.fromkeys(U,False);four=dict.fromkeys(U,False)
    for k,j in enumerate(U):
        p=q=False
        for i in reversed(U[:k]):
            v=B[i,j]
            g.add(neg(v),neg(q))
            a=g.both(v,two[i]);b=g.both(v,four[i]);c=g.both(v,p)
            two[i]=g.either(two[i],v);four[i]=g.either(four[i],c)
            p=g.either(p,a);q=g.either(q,b)
    return four

def formula(U,tight):
    g=CNF();u=set(U)
    W=tuple(i for i in P if i not in u)
    B={(i,j):False if j>=18 and (i in u or i==18) else g.new() for i,j in pairs}
    T=ap(g,P,B)
    for i in U:g.add(T[i])
    if tight:
        # The other two starts must hit different suffix columns.
        # The earliest outside row hits one column; if it were not
        # a start, that column could not hit any subsequent start.
        g.add(T[W[0]])
        g.card([T[i] for i in W],2,True)
    g.card([T[i] for i in W],2)
    inner=ap(g,U,B)
    for i in U[:9]:g.add(inner[i])
    for s in C(U,3):g.add(*(B[p] for p in C(s,2)))
    for s in C(P,4):
        if len(u.intersection(s))<3:g.add(*(B[p] for p in C(s,2)))
    for i in P:
        g.card([B[min(i,j),max(i,j)] for j in P if i!=j],5,True)
    for i in U:
        g.card([B[min(i,j),max(i,j)] for j in U if j!=i],6,True)
    for i in W:
        g.card([B[min(i,j),max(i,j)] for j in U],5)
        g.add(B[i,18],B[i,19])
    # Each column after U can meet at most one of U's nine starts;
    # if two such prefix vertices were red to one another, at least
    # seven common red neighbours in U would have to be a blue clique.
    for p in C(range(U[-1]+1,18),2):g.add(B[p])
    ap(g,V,B)
    return g,B

def checked_proof(f,pr,seconds):
    # Some solvers emit no empty clause when contradiction is found
    # during input loading. Explicitly try a final empty-clause RUP
    # step, and keep it only if the independent checker proves it.
    deadline=monotonic()+seconds
    checked=[]
    with Minisat22() as s:
        dead=False
        for c in f.cl:
            if not s.add_clause(c,no_return=False):
                dead=True;break
        if dead:return ["0"]
        for n,line in enumerate([*pr,"0"]):
            if n%2048==0 and monotonic()>deadline:return None
            w=line.split()
            if not w or w[0]=="d":continue
            assert w[-1]=="0"
            c=list(map(int,w[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:
                continue
            checked.append(line)
            if not c:return checked
            if not dead:dead=not s.add_clause(c,no_return=False)
    return None

def solve(f,seconds):
    with Glucose4(bootstrap_with=f.cl,with_proof=True) as s:
        tm=Timer(seconds,s.interrupt);tm.start()
        try:v=s.solve_limited(expect_interrupt=True)
        finally:tm.cancel();tm.join()
        if v is True:return "SAT",set(s.get_model())
        if v is None:return "unknown",None
        pr=s.get_proof()
    pr=checked_proof(f,pr,max(1.0,seconds*3))
    return ("checked",pr) if pr is not None else ("unchecked",None)

def direct(B,n,k):
    vv=range(n)
    return (sum(all(p not in B for p in C(s,2)) for s in C(vv,k)),
            sum({(x,f),(b,f),(b,e),(c,e),(c,d)}<=B for x,b,c,d,e,f in C(vv,6)))

def test_full(pre,tag):
    g=CNF();vv=tuple(range(25))
    D={(i,j):i>=18 if j==24 else ((i,j) in pre) if j<18 else g.new() for i,j in C(vv,2)}
    ap(g,vv,D)
    for s in C(vv,5):g.add(*(D[p] for p in C(s,2)))
    status,result=solve(g,1)
    if status=="SAT":
        blue={p for p,x in D.items() if x is True or (type(x) is int and x in result)}
        mask=hex(sum(1<<k for k,p in enumerate(C(vv,2)) if p not in blue))
        counts=direct(blue,25,5)
        print("FULL 25-vertex certificate a=19:",counts,"red mask",mask,flush=True)
        assert counts==(0,0)
    elif status=="checked":
        retain(g,result,tag+"-full")
    return status

def retain(f,proof,tag):
    # The bundle contains the actual accepted additions, not merely
    # a hash of the solver's unverified trace.
    data=("\n".join(proof)+"\n").encode()
    with gzip.open(out/(tag+".rup.gz"),"wb",compresslevel=1) as w:w.write(data)
    cnf=(f"p cnf {f.n} {len(f.cl)}\n"+
         "".join(" ".join(map(str,c))+" 0\n" for c in f.cl)).encode()
    with gzip.open(out/(tag+".cnf.gz"),"wb",compresslevel=1) as w:w.write(cnf)
    return sha256(sha256(cnf).digest()+sha256(data).digest()).hexdigest()

places=list(C(range(15),12))
def wave(tight,limit):
    stats=Counter();full=Counter();manifest=[];retry=[]
    def case(U,sec):
        tag=("14-" if tight else "all-")+"-".join(str(x+1) for x in U)
        if 17-U[-1]>=6:
            manifest.append((tag,"tail blue K6"));return "tail blue K6"
        g,B=formula(U,tight)
        st,x=solve(g,sec)
        if st=="checked":
            h=retain(g,x,tag);manifest.append((tag,h))
        elif st=="SAT":
            blue={p for p,v in B.items() if type(v) is int and v in x}
            pre={p for p in blue if p[1]<18}
            T={b for b,c,d,e in C(P,4) if {(b,e),(c,e),(c,d)}<=pre}
            assert set(U)=={i for i in P if (i,18) not in blue and (i,19) not in blue}
            assert set(U)<=T and (not tight or len(T)==14)
            assert direct(pre,18,4)==(0,0) and direct(blue,20,5)==(0,0)
            if stats["SAT"]<3:
                print("red-pair projection SAT: |T|",len(T),"placement",U,
                      "20-vertex red mask",hex(sum(1<<k for k,p in enumerate(pairs)
                                                  if p not in blue)),flush=True)
                fst=test_full(pre,tag);full[fst]+=1
        return st
    for U in places:
        if monotonic()-start>=limit:break
        st=case(U,.35 if tight else .28)
        stats[st]+=1
        if st in ("unknown","unchecked"):retry.append((U,st))
        if full["SAT"]:break
    for U,old in retry:
        if monotonic()-start>=limit or full["SAT"]:break
        st=case(U,2.5)
        stats[old]-=1;stats[st]+=1
    text="".join(f"{a} {b}\n" for a,b in sorted(manifest))
    (out/("tight.manifest" if tight else "general.manifest")).write_text(text)
    print("required starts",14 if tight else "unrestricted",
          "placement counts",dict(stats),"unstarted",455-sum(stats.values()),
          "manifest SHA256",sha256(text.encode()).hexdigest(),
          "fixed-prefix full checks",dict(full),"seconds elapsed",round(monotonic()-start,1),
          flush=True)
    return bool(full["SAT"])
if not wave(True,144):
    wave(False,263)
print("independently checked proof bundles",out,flush=True)
```
