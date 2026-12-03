```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

end = monotonic() + 278
d = 15
M = 21-d
V = range(1,29)
RR = list(combinations(range(d),2))
rn = {ab:i for i,ab in enumerate(RR)}
zig = (0,8,1,7,2,6,3,5,4)
z9 = [tuple(sorted(t)) for t in zip(zig,zig[1:])]
z7 = [(0,6),(1,6),(1,5),(2,5),(2,4),(3,4)]
words = {w for w in range(512) if any(not (w>>a&1) and w>>b&1 for a,b in z9)}
for m in range(10,d+1):
    words = {w for w in range(1<<m)
             if all((w % (1<<i) | ((w>>(i+1))<<i)) in words for i in range(m))}
m9 = [sum(1<<rn[s[a],s[b]] for a,b in z9) for s in combinations(range(d),9)]

# For a single blue neighbour b, precompute each possible blue path's
# internal RR mask, its required bR edges, and the gaps where it fits.
def pack(s,k,z):
    t = s[:k]+(-1,)+s[k:]
    mask = 0
    inc = []
    for a,h in z:
        u,v = t[a],t[h]
        if min(u,v)<0: inc.append(max(u,v)+1)
        else: mask |= 1<<rn[u,v]
    lo = s[k-1]+1 if k else 0
    hi = s[k] if k<len(s) else d
    return mask,tuple(sorted(inc)),((1<<(hi-lo+1))-1)<<lo

def catalogue(n,z,allpos):
    out = {}
    for s in combinations(range(d),n):
        for k in (range(n+1) if allpos else (0,)):
            mask,c,gs = pack(s,k,z)
            out[mask,c] = out.get((mask,c),0) | gs
    return [(mask,c,gs) for (mask,c),gs in out.items()]

cat9 = catalogue(8,z9,True)
cat7 = catalogue(6,z7,False)
cat4 = catalogue(3,[(0,1),(1,2),(2,3),(0,3)],True)

def local(w):
    red = sum(1<<i for i,(a,b) in enumerate(RR) if not(w>>a&1) and w>>b&1)
    needed = 0
    for m in m9:
        h = red&m
        assert h
        if not h&(h-1): needed |= h
    main,extra = {},{}
    for cat,dest in ((cat9,main),(cat7,extra)):
        for mask,c,gs in cat:
            if not red&mask: dest[c] = dest.get(c,0)|gs
    for mask,c,gs in cat4:
        if needed&mask == mask:
            neg = tuple(-x for x in c)
            main[neg] = main.get(neg,0)|gs
    table = {}
    for g in range(d+1):
        cs = [c for c,gs in main.items() if gs>>g&1]
        cs.extend((-(a+1),-(b+1)) for a in range(g) for b in range(g,d))
        for later in (False,True):
            clauses = cs + ([c for c,gs in extra.items() if gs>>g&1] if later else [])
            with Solver(name='m22',bootstrap_with=clauses) as s:
                if not s.solve():
                    table[g,later]=None
                    continue
                model=set(s.get_model())
                units=set()
                for v in range(1,d+1):
                    sign = v if v in model else -v
                    if not s.solve(assumptions=[-sign]): units.add(sign)
                table[g,later] = sorted({(x,) for x in units} |
                                        {c for c in clauses if all(abs(x) not in
                                         {abs(u) for u in units} for x in c)})
    return red,needed,table

def base():
    e={ab:i for i,ab in enumerate(combinations(V,2),1)}
    top=T=len(e)+1; cl=[[T]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        z=var(); add(-a,z); add(-b,-c,z); add(-z,a,b); add(-z,a,c)
        return z
    def one(row):
        add(*row)
        for a,b in combinations(row,2): add(-a,-b)
    E=e.copy(); add(-E[1,2]); E[1,2]=-T
    for i in range(22,28): add(-E[i,28]); E[i,28]=-T
    side={ab:var() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,side[a,c]); add(-ac,-bc,-side[a,b]); add(-ab,-ac,-side[b,c])
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        if left: return gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
    for i in range(3,21): add(-D(True,9,i,28))
    prev=-T
    for i in range(1,28):
        if i>=3:
            h=D(True,7,i,27)
            add(-prev,-E[i,28],h); add(-prev,E[i,28],-h)
        prev=gate(prev,-E[i,28],T)
    seen=-T
    for j in range(3,29):
        x,y=E[1,j],E[2,j]
        h,k=D(False,6,3,j),D(False,8,3,j)
        add(-k,x); add(-k,y); add(-seen,x,y)
        if j<28: add(-x,k,seen); add(-y,h,seen); add(-x,-y,k)
        seen=gate(seen,h,-y)
    add(seen)
    P=[[var() for _ in range(M+1)] for a in range(d)]
    Q=[[var() for _ in range(d+1)] for t in range(M)]
    labels=[var() for a in range(d)]
    for a,row in enumerate(P):
        one(row)
        for h,x in enumerate(row):
            u=a+1+h
            add(-x,E[u,28])
            add(-x,-labels[a],-side[u,28]); add(-x,labels[a],side[u,28])
            if a:
                for k in range(h+1,M+1): add(-P[a-1][k],-x)
    for t,row in enumerate(Q):
        one(row)
        for g,y in enumerate(row):
            add(-y,-E[g+t+1,28])
            if t:
                for h in range(g+1,d+1): add(-Q[t-1][h],-y)
            if g: add(-y,*P[g-1][:t+1])
            if g<d: add(-y,*P[g][t+1:])
    add(*Q[0][:12])
    logical=[]
    for a,b in RR:
        r=var(); logical.append(r)
        for h,x in enumerate(P[a]):
            for k in range(h,M+1):
                y=P[b][k]; s=E[a+1+h,b+1+k]
                add(-x,-y,-r,s); add(-x,-y,r,-s)
    X=[[var() for a in range(d)] for t in range(M+6)]
    for t,row in enumerate(X):
        for g,y in (enumerate(Q[t]) if t<M else [(d,T)]):
            b=g+t+1
            for a,x in enumerate(row):
                for h,z in enumerate(P[a]):
                    if t<M and ((a<g)!=(h<=t)): continue
                    u=a+1+h; s=E[min(u,b),max(u,b)]
                    add(-y,-z,-x,s); add(-y,-z,x,-s)
    D.cache_clear()
    return cl,top,T,e,labels,logical,Q,X

basecl,top,T,e,labels,logical,Q,X=base()
print("d=15:",len(words),"templates; symbolic base variables/clauses",top,len(basecl),flush=True)

def branch(w):
    red,needed,table=local(w)
    cl=basecl+[[x if w>>a&1 else -x] for a,x in enumerate(labels)]
    for i,r in enumerate(logical):
        if needed>>i&1: cl.append([r])
        elif not red>>i&1: cl.append([-r])
    for t,row in enumerate(X):
        for g,y in (enumerate(Q[t]) if t<M else [(d,T)]):
            cond=table[g,t>0]
            prefix=[] if y==T else [-y]
            if cond is None: cl.append(prefix)
            else:
                for c in cond:
                    cl.append(prefix+[row[k-1] if k>0 else -row[-k-1] for k in c])
    return cl,sum(table[g,False] is not None for g in range(12))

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

def cert(model):
    pos=set(model); r={ab:x in pos for ab,x in e.items()}
    mc=sum(r[a,b] and r[b,c] and r[c,h] and r[a,h] for a,b,c,h in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d0,g] or r[d0,f] or r[e0,f])
           for a,b,c,d0,e0,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

checked=[]; unknown=[]; total=0; manifest=sha256()
# Deterministic interleaving samples all parts of the template list.
ws=sorted(words)
for index in range(len(ws)):
    if monotonic()>end-8: break
    w=ws[(43*index)%len(ws)]
    cl,ng=branch(w)
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        s.conf_budget(38000)
        timer=Timer(max(.2,min(6,end-monotonic()-3)),s.interrupt); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        if ans:
            cert(s.get_model()); break
        if ans is None:
            unknown.append(w); continue
        proof=s.get_proof(); status,k=check(cl,proof,min(end,monotonic()+7))
        if status=="NOT-RUP": raise RuntimeError((w,status,k))
        if status=="CHECKED":
            checked.append(w); total+=k
            manifest.update(f"{w:04x} {len(cl)} {k}\n".encode())
            for line in proof: manifest.update((line+"\n").encode())
        else: unknown.append(w)
    if index%15==0: print("tested",index+1,"checked",len(checked),flush=True)
print("degree 15 CHECKED",len(checked),"RUP additions",total,
      "aggregate SHA256",manifest.hexdigest(),flush=True)
print("checked words:",' '.join(f"{w:04x}" for w in sorted(checked)),flush=True)
print("unresolved tested:",' '.join(f"{w:04x}" for w in sorted(unknown)),
      "untested",len(words)-len(checked)-len(unknown),flush=True)
```
