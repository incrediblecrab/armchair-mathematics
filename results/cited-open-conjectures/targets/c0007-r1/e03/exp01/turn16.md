```python
from itertools import combinations as C
from collections import Counter
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
import tempfile, gzip
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Strengthen the canonical endpoint search by saturating interior edges.
# In each fixed-a case take an avoiding graph with the maximum number
# of blue edges. Every red edge except (j,25) with j<a must create
# an AP6 if recoloured. Compute this predicate exactly for *all five*
# possible roles of a candidate edge. Both endpoints still depend
# solely on the interior and a.
start=monotonic()
V=tuple(range(1,26)); I=V[1:-1]; P=tuple(C(V,2))
out=Path(tempfile.mkdtemp(prefix="ap6-saturation-"))

def neg(x):
    return not x if type(x) is bool else -x

class Gates:
    def __init__(self):
        self.n=0; self.cl=[]; self.cache={}
    def new(self):
        self.n+=1; return self.n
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
        key=(min(x,y),max(x,y))
        if key not in self.cache:
            z=self.new(); self.cache[key]=z
            self.add(-x,z);self.add(-y,z);self.add(x,y,-z)
        return self.cache[key]
    def both(self,x,y):
        return neg(self.either(neg(x),neg(y)))
    def card(self,lits,bound,atleast=False):
        lits=list(lits)
        bound-=sum(x is True for x in lits)
        vs=[x for x in lits if type(x) is int]
        if atleast:vs=[-x for x in vs];bound=len(vs)-bound
        if bound<0:self.add();return
        if bound>=len(vs):return
        obj=CardEnc.atmost(vs,bound,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,obj.nv);self.cl.extend(obj.clauses)

def lines(vertices,kind):
    if kind in ("top","bottom"):
        return [[(i,j) for i in (vertices if kind=="top" else vertices[::-1]) if i<j]
                for j in vertices[1:]]
    return [[(i,j) for j in (vertices if kind=="left" else vertices[::-1]) if i<j]
            for i in vertices[:-1]]

def passes(g,V,B,kinds):
    # Before evaluating a cell of a line, 'seen' is the disjunction
    # of eligible previous blue cells, strictly excluding this cell.
    prev={p:True for p in B}
    levels=[prev];holes=[]
    for k,kind in enumerate(kinds):
        nextlev={}
        for line in lines(V,kind):
            # Structurally feasible cells after k strips. Their number
            # of nonempty lines is n-1-k in both orientations.
            seen=False
            for p in line:
                nextlev[p]=seen
                seen=g.either(seen,g.both(prev[p],B[p]))
            if seen is not False:holes.append(neg(seen))
        prev=nextlev; levels.append(prev)
    return levels,holes

# Verify the role predicate independently, including red edges, on
# all 32768 ordered 6-vertex graphs and on random 9-vertex graphs.
# These Boolean scans share no SAT variables or solver assumptions.
import random
rng=random.Random(61025)
def audit(n,masks):
    vv=tuple(range(1,n+1));pp=tuple(C(vv,2));index={p:i for i,p in enumerate(pp)}
    pats=[sum(1<<index[p] for p in ((x,f),(b,f),(b,e),(c,e),(c,d)))
          for x,b,c,d,e,f in C(vv,6)]
    class Bool:
        either=staticmethod(lambda x,y:x or y)
        both=staticmethod(lambda x,y:x and y)
    def precompute(kinds):
        return [[list(map(index.get,line)) for line in lines(vv,kind)] for kind in kinds]
    def scan(bits,tables):
        prev=(1<<len(pp))-1;arr=[prev]
        for table in tables:
            nxt=0
            for line in table:
                seen=0
                for i in line:
                    nxt |= seen<<i
                    seen |= (prev&bits)>>i&1
            prev=nxt; arr.append(nxt)
        return arr
    forward=precompute(("top","right","top","right"))
    backward=precompute(("left","bottom","left","bottom"))
    checked=0
    for m in masks:
        ff=scan(m,forward);rr=scan(m,backward)
        roles=0
        for t in range(5):roles|=ff[t]&rr[4-t]
        hit=0
        for pat in pats:
            diff=pat&~m
            if not diff:hit|=pat
            elif not diff&(diff-1):hit|=diff
        assert roles==hit
        checked+=1
    print("audited exact five-role cell predicates",n,checked,flush=True)
audit(6,range(1<<15))
audit(9,(rng.getrandbits(36) for _ in range(1200)))

def build(a,deficit):
    g=Gates()
    E={p:g.new() for p in C(I,2)}
    inner,_=passes(g,I,E,("left","bottom","left","bottom"))
    # inner[k][i,j] means enough interior blue edges exist AFTER
    # (i,j) in traversal order to fill the final k edge positions.
    T={i:False for i in I}
    left={}
    for j in I:
        danger=False
        for i in I:
            if i>=j:break
            danger=g.either(danger,g.both(E[i,j],inner[3][i,j]))
            T[i]=g.either(T[i],g.both(E[i,j],inner[2][i,j]))
        left[j]=neg(danger)
    if a is None:
        le={0:False,24:True}
        for j in range(1,24):le[j]=g.new()
        for j in range(1,25):g.add(neg(le[j-1]),le[j])
        g.add(le[19])   # independently excluded a>=20
    else:
        le={j:j>=a for j in range(25)}
    B=dict(E);B[1,25]=le[1]
    for j in I:
        B[1,j]=left[j]
        B[j,25]=g.both(le[j],g.either(neg(le[j-1]),neg(T[j])))
    F,hf=passes(g,V,B,("top","right","top","right"))
    R,hr=passes(g,V,B,("left","bottom","left","bottom"))

    for p in P:
        x=B[p]
        w=[g.both(F[t][p],R[4-t][p]) for t in range(5)]
        for y in w:g.add(neg(x),neg(y))
        # Saturate even with a fixed first blue neighbour. Do not
        # require earlier red edges to 25 to be globally unsafe.
        if p[1]!=25:g.add(x,*w)
        else:g.add(neg(le[p[0]]),x,*w)

    # A pass may omit structurally impossible lines entirely. Include
    # these in the deficit: exactly 90-e lines are empty out of the
    # conceptual 24+23+22+21 lines, in EACH peeling direction.
    for hs in (hf,hr):
        missing=90-len(hs)
        assert missing>=0
        g.card(hs, (3 if deficit is None else deficit)-missing)
        if deficit is not None:g.card(hs,deficit-missing,atleast=True)
    for s in C(V,5):g.add(*(B[p] for p in C(s,2)))
    for i in V:g.card([v for p,v in B.items() if i in p],6,atleast=True)
    if a==19:
        # All six eligible suffix neighbours are forced blue. A red
        # suffix triangle misses >=8 of the >=11 AP4 starts in [18],
        # but its common red neighbours must form a blue clique.
        for j in range(19,25):g.add(B[j,25])
        for s in C(range(19,25),3):g.add(*(B[p] for p in C(s,2)))
    return g,B,le

def rup(cl,proof,deadline):
    with Minisat22() as m:
        dead=False
        for c in cl:
            if not m.add_clause(c,no_return=False):
                dead=True;break
        for i,line in enumerate(proof,1):
            if i%1024==0 and monotonic()>deadline:return "check timeout",i
            w=line.split()
            if not w or w[0]=="d":continue
            assert w[-1]=="0"
            c=list(map(int,w[:-1]))
            if not dead and m.propagate(assumptions=[-x for x in c])[0]:
                return "not RUP",i
            if not c:return "checked",i
            if not dead:dead=not m.add_clause(c,no_return=False)
    return "no empty clause",0

def trial(a,d,seconds):
    g,B,le=build(a,d)
    print("case",a,"deficit",d,"variables",g.n,"clauses",len(g.cl),flush=True)
    with Glucose4(bootstrap_with=g.cl,with_proof=True) as s:
        tm=Timer(seconds,s.interrupt);tm.start()
        try:ans=s.solve_limited(expect_interrupt=True)
        finally:tm.cancel();tm.join()
        print("solver status",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is None:return "unknown"
        if ans is True:
            pos={x for x in s.get_model() if x>0}
            ev=lambda x:x if type(x) is bool else (abs(x) in pos)==(x>0)
            blue={p for p,v in B.items() if ev(v)}
            aa=next(i for i in range(1,25) if ev(le[i]))
            nr=sum(all(p not in blue for p in C(ss,2)) for ss in C(V,5))
            na=sum({(x,f),(b,f),(b,e),(c,e),(c,t)}<=blue for x,b,c,t,e,f in C(V,6))
            mask=hex(sum(1<<i for i,p in enumerate(P) if p not in blue))
            print("full certificate: a",aa,"blue edges",len(blue),
                  "red K5 / 53130",nr,"blue AP6 / 177100",na,"red mask",mask,flush=True)
            assert nr==na==0 and (d is None or len(blue)==90-d)
            (out/"witness.txt").write_text(mask+"\n")
            return "SAT"
        pr=s.get_proof()
    tag=f"a{a}-d{d}"
    data=("\n".join(pr)+"\n").encode()
    with gzip.open(out/(tag+".rup.gz"),"wb",compresslevel=1) as w:w.write(data)
    with gzip.open(out/(tag+".cnf.gz"),"wt",compresslevel=1) as w:
        w.write(f"p cnf {g.n} {len(g.cl)}\n")
        for c in g.cl:w.write(" ".join(map(str,c))+" 0\n")
    state,step=rup(g.cl,pr,min(start+267,monotonic()+26))
    print("independent proof check",state,step,"lines",len(pr),
          "sha256",sha256(data).hexdigest(),flush=True)
    return state

status={}
for a,d,seconds in [(19,0,22),(19,3,22),(None,0,35),(19,1,20),(19,2,20),
                     (None,3,24),(None,1,20),(None,2,20),(None,None,32)]:
    left=253-(monotonic()-start)
    if left<3:break
    z=trial(a,d,min(seconds,left))
    status[a,d]=z
    if z=="SAT":break
print("saturated endpoint case/budget partition",status,"proof directory",out,flush=True)
```
