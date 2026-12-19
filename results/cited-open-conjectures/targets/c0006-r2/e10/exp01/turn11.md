```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from collections import Counter
from pysat.solvers import Solver

end = monotonic() + 278
zig = (0,8,1,7,2,6,3,5,4)
pairs = [tuple(sorted(t)) for t in zip(zig,zig[1:])]
good = {w for w in range(512) if any(not (w>>a&1) and w>>b&1 for a,b in pairs)}
for m in range(10,17):
    good = {w for w in range(1<<m)
            if all(((w % (1<<i)) | ((w>>(i+1))<<i)) in good for i in range(m))}
rr = list(combinations(range(16),2))
idx = {ab:i for i,ab in enumerate(rr)}
masks = [sum(1<<idx[s[a],s[b]] for a,b in pairs) for s in combinations(range(16),9)]
templates = {}
for w in sorted(good):
    red = sum(1<<i for i,(a,b) in enumerate(rr) if not(w>>a&1) and w>>b&1)
    hits = {m & red for m in masks}
    assert 0 not in hits
    mandatory = {s.bit_length()-1 for s in hits if s & (s-1) == 0}
    templates[w] = red,mandatory
print("Degree 16: templates, mandatory RR edge count distribution:",
      len(templates),sorted(Counter(len(f) for _,f in templates.values()).items()),flush=True)

class Form:
    def __init__(self,n):
        self.n=n; self.V=range(1,n+1)
        self.e={ab:i for i,ab in enumerate(combinations(self.V,2),1)}
        self.top=self.T=len(self.e)+1
        self.cl=[[self.T]]
    def var(self):
        self.top+=1
        return self.top
    def add(self,*ls):
        T=self.T
        if T not in ls and not any(-a in ls for a in ls):
            self.cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def gate(self,a,b,c):
        T=self.T
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        z=self.var()
        self.add(-a,z); self.add(-b,-c,z); self.add(-z,a,b); self.add(-z,a,c)
        return z
    def init_paths(self,E):
        T=self.T
        @lru_cache(None)
        def D(left,k,i,j):
            if j-i+1<k: return -T
            if k==1: return T
            if left: return self.gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
            return self.gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
        return D
    def cycles(self,E):
        side={ab:self.var() for ab in combinations(self.V,2)}
        for a,b,c in combinations(self.V,3):
            ab,bc,ac=E[a,b],E[b,c],E[a,c]
            self.add(-ab,-bc,side[a,c]); self.add(-ac,-bc,-side[a,b]); self.add(-ab,-ac,-side[b,c])
        return side

def kernel():
    # Keep the 16 red neighbours, then the six forced blue neighbours
    # 22,...,27, then 28. This is a necessary ordered induced subgraph,
    # not a putative counterexample. No assumption on deleted edges.
    f=Form(23); E=f.e.copy()
    for i in range(1,23):
        E[i,23]=f.T if i<=16 else -f.T
        f.add(f.e[i,23] if i<=16 else -f.e[i,23])
    f.cycles(E); D=f.init_paths(E)
    for i in range(1,16): f.add(-D(True,9,i,23))
    D.cache_clear()
    return f,[E[a+1,b+1] for a,b in rr]

def full():
    f=Form(28); E=f.e.copy(); T=f.T
    f.add(-E[1,2]); E[1,2]=-T
    for i in range(22,28):
        f.add(-E[i,28]); E[i,28]=-T
    side=f.cycles(E); D=f.init_paths(E)
    for i in range(3,21): f.add(-D(True,9,i,28))
    prev=-T
    for i in range(1,28):
        if i>=3:
            h=D(True,7,i,27)
            f.add(-prev,-E[i,28],h); f.add(-prev,E[i,28],-h)
        prev=f.gate(prev,-E[i,28],T)
    seen=-T
    for j in range(3,29):
        x,y=E[1,j],E[2,j]
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        f.add(-h8,x); f.add(-h8,y); f.add(-seen,x,y)
        if j<28:
            f.add(-x,h8,seen); f.add(-y,h6,seen); f.add(-x,-y,h8)
        seen=f.gate(seen,h6,-y)
    f.add(seen)
    # P[a,d] means that the (a+1)-st red neighbour is vertex a+1+d.
    # The five omitted vertices in [21] allow exactly six possible shifts.
    P=[[f.var() for d in range(6)] for a in range(16)]
    slots=[[] for i in range(22)]
    for a in range(16):
        f.add(*P[a])
        for x,y in combinations(P[a],2): f.add(-x,-y)
        for d in range(6):
            i=a+1+d
            slots[i].append(P[a][d]); f.add(-P[a][d],E[i,28])
            if a:
                for h in range(d+1,6): f.add(-P[a-1][h],-P[a][d])
    for i in range(1,22): f.add(-E[i,28],*slots[i])
    logical=[]; labels=[]
    for a in range(16):
        label=f.var(); labels.append(label)
        for d,x in enumerate(P[a]):
            sink=-side[a+1+d,28]
            f.add(-x,-label,sink); f.add(-x,label,-sink)
    for a,b in rr:
        r=f.var(); logical.append(r)
        for i,x in enumerate(P[a]):
            for j in range(i,6):
                y=P[b][j]; s=E[a+1+i,b+1+j]
                f.add(-x,-y,-r,s); f.add(-x,-y,r,-s)
    D.cache_clear()
    return f,logical,labels

def constraints(w,logical,labels=()):
    red,mandatory=templates[w]
    ans=[[r] for i,r in enumerate(logical) if i in mandatory]
    ans.extend([-r] for i,r in enumerate(logical) if not(red>>i&1))
    ans.extend([x if w>>i&1 else -x] for i,x in enumerate(labels))
    return ans

def check(cl,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof+['0']:
            if line.startswith('d '): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-u for u in c])
            if ok: return "NOT-RUP",k
            k+=1
            if not c: return "CHECKED",k
            v.add_clause(c)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k

def trial(f,units,secs,cksecs):
    cl=f.cl+units
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(.1,min(secs,end-monotonic()-2)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        if ans: return "SAT",s.get_model()
        if ans is None: return "UNKNOWN",s.accum_stats()["conflicts"]
        pr=s.get_proof()
        status,k=check(cl,pr,min(end,monotonic()+cksecs))
        ph=sha256()
        for line in pr: ph.update((line+"\n").encode())
        return status,(k,ph.hexdigest())

def cert(f,model):
    r={ab:x in setmodel for setmodel in [set(model)] for ab,x in f.e.items()}
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(f.V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(f.V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in f.V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

f,logical=kernel()
remaining=[]
for w in sorted(good):
    if monotonic()>end-9:
        remaining.append(w); continue
    status,detail=trial(f,constraints(w,logical),2,3)
    print("kernel",f"{w:04x}",status,detail if status!="SAT" else "",flush=True)
    if status!="CHECKED": remaining.append(w)
print("Degree-16 templates not ruled out by the kernel:",[f"{w:04x}" for w in remaining],flush=True)

if remaining and monotonic()<end-9:
    f,logical,labels=full()
    print("Full symbolic-placement base variables, clauses:",f.top,len(f.cl),flush=True)
    completed=[]
    for w in sorted(remaining,key=lambda w:-len(templates[w][1])):
        if monotonic()>end-9: break
        status,detail=trial(f,constraints(w,logical,labels),9,15)
        print("full",f"{w:04x}",status,detail if status!="SAT" else "",flush=True)
        if status=="SAT":
            cert(f,detail); break
        if status=="CHECKED": completed.append(w)
    print("Checked exclusions on full placements beyond the kernel:",
          [f"{w:04x}" for w in completed],flush=True)
```
