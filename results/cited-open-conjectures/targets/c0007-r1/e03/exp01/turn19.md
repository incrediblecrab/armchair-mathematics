```python
from itertools import combinations as C
from collections import Counter
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
import gzip, tempfile
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# Next open stratum of a=19: exactly 13 AP4 starts in P=[18].
# Every red suffix pair hits two distinct starts: missing >=12 was
# excluded in turn 18. Test three projections in increasing strength:
# one red pair, two disjoint red pairs, and the actual six-column suffix.
# For the matching, all three interleavings are permitted in one CNF.
start=monotonic()
out=Path(tempfile.mkdtemp(prefix="ap6-thirteen-starts-"))
P=tuple(range(18))
def neg(x):
    return not x if type(x) is bool else -x

class Gates:
    def __init__(self):
        self.n=0; self.cl=[]; self.cache={}
    def new(self):
        self.n+=1; return self.n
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
    def card(self,lits,bound,lower=False,guard=True):
        vs=[]
        for x in lits:
            if x is True:bound-=1
            elif x is not False:vs.append(x)
        if lower:vs=[-x for x in vs];bound=len(vs)-bound
        if bound<0:self.add(neg(guard));return
        if bound>=len(vs) or guard is False:return
        if bound==0:
            for v in vs:self.add(neg(guard),-v)
            return
        obj=CardEnc.atmost(vs,bound,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,obj.nv)
        if guard is True:self.cl.extend(obj.clauses)
        else:self.cl.extend([neg(guard),*c] for c in obj.clauses)

def ap(g,U,B):
    two=dict.fromkeys(U,False);four=dict.fromkeys(U,False)
    for k,j in enumerate(U):
        short=long=False
        for i in reversed(U[:k]):
            v=B[i,j]
            g.add(neg(v),neg(long))
            a=g.both(v,two[i]);b=g.both(v,four[i]);c=g.both(v,short)
            two[i]=g.either(two[i],v);four[i]=g.either(four[i],c)
            short=g.either(short,a);long=g.either(long,b)
    return four

def make(h):
    g=Gates()
    H=tuple(range(18,18+h));last=18+h
    V=tuple(range(last+1))
    # Keep vertex 25 in each projection (relabelled as 'last').
    B={(i,j):i>=18 if j==last else False if h==2 and i==18 and j==19
       else g.new() for i,j in C(V,2)}
    T=ap(g,P,B);ap(g,V,B)
    g.card(T.values(),13,True);g.card(T.values(),13)
    for s in C(P,4):g.add(*(B[p] for p in C(s,2)))
    for i in P:g.card([B[min(i,j),max(i,j)] for j in P if i!=j],5,True)
    # e(P)>=58 and at most 62; use the original small degree lemma,
    # not any exclusion particular to e(P)=58.
    # Bound holes instead of adding a wide total-edge counter:
    # residual lines in inner-to-outer peeling have deficit <=4.
    prev={p:True for p in C(P,2)}
    holes=[]
    for kind in ("left","bottom","left","bottom"):
        nxt={}
        lines=([[(i,j) for j in P if j>i] for i in P[:-1]] if kind=="left" else
               [[(i,j) for i in reversed(P) if i<j] for j in P[1:]])
        for line in lines:
            hit=False
            for p in line:
                nxt[p]=hit
                hit=g.either(hit,g.both(prev[p],B[p]))
            if hit is not False:holes.append(neg(hit))
        prev=nxt
    g.card(holes,4-(62-len(holes)))
    # Every red suffix pair has >=11 common red starts. Hence H has
    # no red triangle: even 13-3=10 common red starts would have to
    # form a blue clique. Consequently only suffix pairs need K5 tests.
    for s in C(H,3):g.add(*(B[p] for p in C(s,2)))
    patterns=([(0,1,2,3),(0,2,1,3),(0,3,1,2)] if h==4 else [])
    if patterns:
        choices=[]
        for i,j,k,l in patterns:
            choices.append(g.both(neg(B[H[i],H[j]]),neg(B[H[k],H[l]])))
        g.add(*choices)
    hit={(i,j):g.both(T[i],B[i,j]) for i in P for j in H}
    for j in H:
        # A start that hits j must be j's first blue prefix neighbour.
        for i in P:
            for q in range(i):g.add(neg(hit[i,j]),neg(B[q,j]))
    for j,k in C(H,2):
        red=neg(B[j,k])
        if red is False:continue
        g.add(neg(red),*(hit[i,j] for i in P))
        g.add(neg(red),*(hit[i,k] for i in P))
        for i in P:g.add(neg(red),neg(hit[i,j]),neg(hit[i,k]))
        common={i:g.both(neg(B[i,j]),neg(B[i,k])) for i in P}
        for s in C(P,3):
            g.add(neg(red),*(neg(common[i]) for i in s),*(B[p] for p in C(s,2)))
        g.card(common.values(),12,guard=red)
        if h==2:
            # At size 11 every vertex of the common-start core has
            # internal blue degree >=5 (red neighbours form a blue clique).
            U={i:g.both(common[i],T[i]) for i in P[:15]}
            for i in P[:15]:
                g.card([g.both(U[q],B[min(i,q),max(i,q)]) for q in P[:15] if q!=i],
                       5,True,guard=U[i])
    return g,B,T,V

def check(cl,pr,deadline):
    with Minisat22() as s:
        dead=False
        for c in cl:
            if not s.add_clause(c,no_return=False):
                dead=True;break
        accepted=[]
        for no,line in enumerate([*pr,"0"]):
            if no%2048==0 and monotonic()>deadline:return None
            a=line.split()
            if not a or a[0]=="d":continue
            assert a[-1]=="0"
            c=list(map(int,a[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:continue
            accepted.append(line)
            if not c:return accepted
            if not dead:dead=not s.add_clause(c,no_return=False)
    return None

manifest=[]
def retain(tag,cl,n,pr):
    b=("\n".join(pr)+"\n").encode()
    c=(f"p cnf {n} {len(cl)}\n"+"".join(" ".join(map(str,row))+" 0\n" for row in cl)).encode()
    for ext,data in (("rup",b),("cnf",c)):
        with gzip.open(out/(tag+"."+ext+".gz"),"wb",compresslevel=1) as w:w.write(data)
    manifest.append(tag+" "+sha256(c).hexdigest()+" "+sha256(b).hexdigest())

def solve(h,holes,seconds,fixed=None):
    g,B,T,V=bases[h]
    cl=g.cl.copy()
    for i,v in T.items():
        required=(i<15 and i not in holes)
        if type(v) is bool:
            if v!=required:cl.append([])
        else:cl.append([v if required else -v])
    if fixed is not None:
        for p in C(P,2):cl.append([B[p] if p in fixed else -B[p]])
    with Glucose4(bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt);timer.start()
        try:v=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if v is None:return "unknown",None
        if v is True:
            pos=set(s.get_model())
            blue={p for p,x in B.items() if x is True or (type(x) is int and x in pos)}
            return "SAT",blue
        pr=s.get_proof()
    pr=check(cl,pr,min(start+274,monotonic()+max(2,seconds*3)))
    if pr is None:return "unchecked",None
    tag=f"h{h}-holes{holes[0]+1}-{holes[1]+1}"
    if fixed is not None:
        tag+="-fixed-"+sha256(str(sorted(fixed)).encode()).hexdigest()[:12]
    retain(tag,cl,g.n,pr)
    return "checked",None

def certificate(B,V):
    return (sum(all(p not in B for p in C(s,2)) for s in C(V,5)),
            sum({(x,f),(b,f),(b,e),(c,e),(c,d)}<=B for x,b,c,d,e,f in C(V,6)),
            hex(sum(1<<i for i,p in enumerate(C(V,2)) if p not in B)))

bases={h:make(h) for h in (2,4,6)}
for h,(g,B,T,V) in bases.items():
    print("suffix columns",h,"vars",g.n,"clauses",len(g.cl),flush=True)
cases=list(C(range(15),2))
# Prioritize holes at the right end, where prefix starts have few witnesses.
cases.sort(key=lambda t:(-sum(t),-max(t)))
closed={}
models=Counter();fixedchecks=Counter();status={};found=False
for h,limit in ((2,102),(4,174),(6,254)):
    remaining=[t for t in cases if t not in closed]
    for k,t in enumerate(remaining):
        avail=limit-(monotonic()-start)
        if avail<1 or found:break
        secs=min(4,max(.15,.80*avail/(len(remaining)-k)))
        st,b=solve(h,t,secs)
        status[h,t]=st
        if st=="checked":closed[t]=h
        if st!="SAT":continue
        models[h]+=1
        if h==6 or models[h]<=2:
            cert=certificate(b,bases[h][3])
            print("verified model" if h==6 else "projection model",
                  "columns",h,"nonstarts among first 15",tuple(i+1 for i in t),
                  "red K5, blue AP6, red mask",cert,flush=True)
            assert cert[:2]==(0,0)
        if h==6:found=True;break
        if models[h]<=8:
            st2,b2=solve(6,t,.9,{p for p in b if p[1]<18})
            fixedchecks[st2]+=1
            if st2=="SAT":
                cert=certificate(b2,tuple(range(25)))
                print("full a=19 certificate: red K5 / 53130, blue AP6 / 177100, red mask",
                      cert,flush=True)
                assert cert[:2]==(0,0)
                found=True;break
    print("stage",h,"statuses",dict(Counter(s for (j,t),s in status.items() if j==h)),
          "cumulative hole patterns excluded",len(closed),"of 105",flush=True)
    if found or len(closed)==105:break
text="\n".join(sorted(manifest))+"\n"
(out/"manifest.txt").write_text(text)
print("a=19, 13 starts: exclusions by smallest certified projection",dict(Counter(closed.values())),
      "unresolved",105-len(closed),"fixed-prefix checks",dict(fixedchecks),
      "full witness",found,"manifest SHA256",sha256(text.encode()).hexdigest(),flush=True)
```
