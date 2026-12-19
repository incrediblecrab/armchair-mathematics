```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# Exact local projection: fill every permissible edge among the 14 red
# neighbours red. This minimizes blue copies simultaneously. In clockwise
# order the permissible pairs are precisely outgoing followed by incoming.
def projection():
    ballots = 0
    survivors = [0]*15
    hist = Counter()
    for ones in combinations(range(14),7):
        S = set(ones)
        if any(2*sum(i < k for i in S) < k for k in range(1,15)):
            continue
        ballots += 1
        blue = [[not (min(i,j) in S and max(i,j) not in S)
                 for j in range(14)] for i in range(14)]
        good = []
        for cut in range(15):
            seq = list(range(cut,14)) + list(range(cut))
            L = [1]*14
            R = [1]*14
            found = False
            for w in range(1,14):
                LL, RR = [], []
                for i in range(14-w):
                    j = i+w
                    b = blue[seq[i]][seq[j]]
                    LL.append(max(L[i], 1+R[i+1] if b else 1))
                    RR.append(max(R[i+1], 1+L[i] if b else 1))
                if max(LL) >= 8:
                    found = True
                    break
                L,R = LL,RR
            if not found:
                survivors[cut] += 1
                good.append(cut)
        hist[len(good)] += 1
    print("ballots",ballots,"AP-compatible counts by cut",survivors,
          "histogram (#compatible cuts: #words)",dict(sorted(hist.items())),flush=True)

class CNF:
    def __init__(self):
        self.n = 1
        self.c = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*l):
        if 1 not in l:
            self.c.append([x for x in l if x != -1])
    def AND(self,a,b):
        if -1 in (a,b): return -1
        if a == 1: return b
        if b == 1: return a
        z = self.var()
        self.add(-z,a); self.add(-z,b); self.add(z,-a,-b)
        return z
    def OR(self,a,b):
        return -self.AND(-a,-b)
    def cap(self,ls,k):
        ls = list(ls)
        k -= ls.count(1)
        ls = [x for x in ls if abs(x)!=1]
        if k<0: self.add()
        elif k==0:
            for x in ls: self.add(-x)
        elif len(ls)>k:
            e=CardEnc.atmost(ls,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=e.nv
            self.c.extend(e.clauses)
    def scan(self,ls,k):
        states=[[1]+[-1]*k]
        for x in ls:
            p=states[-1]
            self.add(-p[k],-x)
            q=[1]
            for a,b in zip(p[1:],p):
                if a==-1 or b==1:
                    z=self.OR(a,self.AND(x,b))
                else:
                    z=self.var()
                    self.add(-a,z); self.add(-x,-b,z)
                    self.add(-z,a,b); self.add(-z,a,x)
                q.append(z)
            states.append(q)
        return states

V=range(25)
pairs=list(combinations(V,2))

class Search(CNF):
    def __init__(self,m,full):
        super().__init__()
        self.B=B={e:self.var() for e in pairs}
        def b(a,c): return B[min(a,c),max(a,c)]
        def peel(inside):
            p=B
            layers=[p]
            empty=[]
            for t in range(6):
                q={}
                rows=(t%2==0) if inside else (t%2==1)
                for v in V:
                    line=([(v,w) for w in V if (v,w) in p] if rows else
                          [(w,v) for w in V if (w,v) in p])
                    if (rows and not inside) or (not rows and inside):
                        line.reverse()
                    if not line: continue
                    seen=-1
                    for e in line:
                        if seen!=-1: q[e]=self.AND(p[e],seen)
                        seen=self.OR(seen,p[e])
                    empty.append(-seen)
                p=q
                layers.append(p)
            assert len(empty)==129
            for x in p.values(): self.add(-x)
            self.cap(empty,129-m)
            return layers
        outer,inner=peel(False),peel(True)
        for t in range(1,6):
            for e in sorted(outer[t].keys() & inner[6-t].keys()):
                self.add(-outer[t][e],-inner[6-t][e])

        D=2*(m-125)
        excess=[]
        self.degree={}
        for v in V:
            d=self.scan([b(v,w) for w in V if w!=v],10+D)[-1]
            self.add(d[10])
            self.degree[v]=[1]+d[11:]+[-1]
            excess.extend(d[11:])
        # Together with either peel-slot budget this forces EXACTLY m blue.
        self.cap(excess,D)
        if not full: return

        o={(a,c):self.var() for a in V for c in V if a!=c}
        for a,c in pairs:
            self.add(b(a,c),o[a,c],o[c,a])
            self.add(-o[a,c],-o[c,a])
            self.add(-b(a,c),-o[a,c]); self.add(-b(a,c),-o[c,a])
        for a,c,d in combinations(V,3):
            # A red triangle forces all its orientations clockwise.
            for u,v,w in ((a,c,d),(c,d,a),(d,a,c)):
                self.add(-o[v,u],b(u,w),b(v,w))
                self.add(b(u,v),b(u,w),b(v,w),o[u,v])
        for a,c,d,e in combinations(V,4):
            self.add(b(a,c),b(c,d),b(d,e),b(a,e))
        deficits=[[],[]]
        for v in V:
            line=[(v+t)%25 for t in range(1,25)]
            pin=self.scan([o[w,v] for w in line],7)
            sout=self.scan([o[v,w] for w in reversed(line)],7)[::-1]
            for i in range(25):
                for h in range(1,8):
                    self.add(-pin[i][h],-sout[i][8-h])
            deficits[0].extend(-x for x in pin[-1][1:])
            deficits[1].extend(-x for x in sout[0][1:])
        for ds in deficits: self.cap(ds,m-125)

def recount(n,bits):
    E={e for e,x in zip(combinations(range(n),2),bits,strict=True) if x=="1"}
    mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
           for a,b,c,d in combinations(range(n),4))
    ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
           and (c,g) not in E and (c,f) not in E and (d,f) not in E
           and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(range(n),8))
    return comb(n,2)-len(E),mc,ap

def verify(clauses,proof,deadline):
    checked=0
    with Minisat22(bootstrap_with=clauses) as v:
        for line in proof+["0"]:
            if line.startswith("d "): continue
            if checked%1024==0 and monotonic()>deadline: return "unchecked: time limit"
            xs=list(map(int,line.split()))
            assert xs and xs.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in xs])
            if ok: return f"unchecked: non-RUP addition {checked+1}"
            checked+=1
            if not xs: return f"verified {checked} additions"
            v.add_clause(xs)
    raise RuntimeError("no contradiction")

def run(f,m,stage,seconds,hints):
    start=monotonic()
    with Glucose4(bootstrap_with=f.c,with_proof=True) as s:
        if hints: s.set_phases(hints)
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(m,stage,len(f.c),"clauses",ans,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-start,2),flush=True)
        if ans is True:
            pos=set(s.get_model())
            bits="".join("0" if f.B[e] in pos else "1" for e in pairs)
            counts=recount(25,bits)
            print(stage,"lex red bits",bits,"(blue,MC4,AP8)",counts,flush=True)
            assert counts[0]==m and counts[2]==0
            if stage=="full": assert counts[1]==0
            return ans,[f.B[e] if f.B[e] in pos else -f.B[e] for e in pairs],counts
        if ans is False:
            proof=s.get_proof() or []
            print(m,stage,"proof lines",len(proof),"sha256",
                  sha256(("\n".join(proof)+"\n").encode()).hexdigest(),
                  verify(f.c,proof,monotonic()+7),flush=True)
        return ans,[],None

projection()
for m in (129,125,128,126,127):
    # First try refuting a necessary subset of the full CNF. A SAT
    # relaxation gives only phase hints, never fixed edges.
    ans,hints,counts=run(Search(m,False),m,"peel+degree relaxation",9,[])
    if counts and counts[1]==0: break
    if ans is not False:
        ans,_,_=run(Search(m,True),m,"full",26,hints)
        if ans is True: break
```
