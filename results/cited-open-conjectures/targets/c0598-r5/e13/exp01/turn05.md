```python
from itertools import combinations as cb, combinations_with_replacement as rep, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def mask(s): return sum(1<<i for i in s)
def U(n): return (1<<(1<<n))-1
@lru_cache(None)
def col(n,i):
    d=1<<i
    return (((1<<d)-1)<<d)*(U(n)//((1<<(2*d))-1))
@lru_cache(90000)
def cube(n,s,x):
    z=U(n)
    for i in bits(s): z &= col(n,i) if x>>i&1 else ~col(n,i)
    return z
E=list(cb(range(6),2)); F=list(cb(range(4),2))
def graph(a,b,w):
    g=[0]*12
    def add(i,j): g[i]|=1<<j; g[j]|=1<<i
    for i,j in product(range(2),range(2,6)): add(i,j)
    if a: add(0,1)
    for h in bits(b): i,j=F[h]; add(2+i,2+j)
    for i in range(6): add(i,6+i)
    for h in bits(w): i,j=E[h]; add(6+i,6+j)
    return g
def append(g,r):
    n=len(g)
    return [x|(((r>>i)&1)<<n) for i,x in enumerate(g)]+[r]
def perm(m,edges,p):
    return mask(edges.index(tuple(sorted((p[i],p[j])))) for h in bits(m) for i,j in [edges[h]])
left={(a,b):{0,1} for a in (0,1) for b in (0,1,3,7,11,12,15,30,31,63)}
left[0,30].add(512); left[0,31]|={512,16384}; left[0,63].add(512)
left[1,7].add(2); left[1,15].add(2); left[1,30].add(512)
left[1,31]|={2,512,16384}; left[1,63]|={2,35,512,518,615,5632,5646,5871,32256,32286,32767}
def sym(a,b):
    return [(s,1-s)+tuple(2+j for j in p) for p in permutations(range(4)) if perm(b,F,p)==b for s in (0,1)]
def maximum(a,b,w,z):
    ok={perm(v,E,p) for p in sym(a,b) for v in left[a,b] if v.bit_count()<=w.bit_count()}
    inc=[mask(h for h,e in enumerate(E) if i in e) for i in range(6)]
    part={}; groups=[[] for i in range(6)]
    for x in bits(z):
        q=x&63
        if q&(q-1): continue
        i=q.bit_length()-1
        t=mask(h for h,(u,v) in enumerate(E) if
               (i==u and x>>(6+v)&1) or (i==v and x>>(6+u)&1))
        if ((w&~inc[i])|t) not in ok: z^=1<<x
        else:
            groups[i].append(x); part[x]=t
    return z,(w,inc,groups,part,ok)
def maxpair(rel,status,private):
    w,inc,groups,part,ok=private
    for h,(i,j) in enumerate(E):
        bit=1<<h; base=(w&~(inc[i]|inc[j]))|(status<<h)
        for x in groups[i]:
            t=base|(part[x]&~bit)
            for y in groups[j]:
                if (t|(part[y]&~bit)) not in ok:
                    rel[x]&=~(1<<y); rel[y]&=~(1<<x)

one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in (0,1)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(t)) for t in zip(p,p[1:])}
    for k in (4,5):
        h=mask(i for i,e in enumerate(cb(range(k),2)) if e in ed)
        x=mask(i for i in range(k) if (i,k) in ed)
        if k==5: one[h].add(x)
        else: two[int((4,5) in ed)][h][x].add(mask(i for i in range(k) if (i,5) in ed))
@lru_cache(None)
def subs(n,k):
    return [([(i,1<<j) for i,j in cb(t,2)],
             [mask(t[i] for i in bits(m)) for m in range(1<<k)])
            for t in cb(range(n),k)]
def pats(g,k):
    return [(mask(i for i,(u,b) in enumerate(ps) if g[u]&b),l) for ps,l in subs(len(g),k)]
def legal(g):
    n=len(g); z=U(n)^cube(n,63,0)
    for h,l in pats(g,5):
        for y in one.get(h,()): z &= ~cube(n,l[-1],l[y])
    return z
@lru_cache(None)
def matches(k,s,x): return tuple(j for j in range(1<<k) if j&s==x)
def relation(n,z,status,pat,parent=None):
    k=6; low=63
    dlo=[{} for _ in range(64)]
    for h,l in pat:
        s=l[-1]; lo=s&low; hi=s>>k
        for x,ys in two[status].get(h,{}).items():
            forbid=0
            for y in ys: forbid |= cube(n,s,l[y])
            forbid &= z
            if not forbid: continue
            v=l[x]; key=(hi,v>>k)
            for q in matches(k,lo,v&low):
                d=dlo[q]; d[key]=d.get(key,0)|forbid
    out=[0]*(1<<n)
    for q,d in enumerate(dlo):
        bad=[0]*(1<<(n-k))
        for (s,v),forbid in d.items():
            for j in matches(n-k,s,v): bad[j]|=forbid
        for j,f in enumerate(bad):
            x=q+64*j
            if z>>x&1:
                y=z&~f
                if parent is not None:
                    v=parent[x&4095]; y &= v|(v<<4096)
                out[x]=y
    return out
def constraints(g,z):
    n=len(g); allv=(1<<n)-1; fixed=[]; extra=[]
    for k in range(1,6):
        for t in cb(range(n),k):
            s=mask(t); cover=s
            for i in t: cover|=g[i]
            gap=allv^cover
            if gap and k==5: continue
            comps=[]; rem=s
            while rem:
                todo=rem&-rem; h=0
                while todo:
                    h|=todo; nbr=0
                    for i in bits(todo): nbr|=s&~g[i]
                    todo=nbr&~h
                comps.append(h); rem &= ~h
            W=z&cube(n,s,0)
            if not gap and (k<=3 or len(comps)>1):
                if not W: return s,None,None
                fixed.append((s,W))
            if k==5: continue
            trigger=z&cube(n,gap,gap)
            if k>=3 and trigger:
                allowed=0
                for c in comps: allowed |= cube(n,c,c)
                trigger &= allowed
            if trigger: extra.append((s,trigger,W))
    return None,fixed,extra
def prune(z,fixed,extra,ad,no):
    both=[a|b for a,b in zip(ad,no)]
    while True:
        old=z
        for s,W in fixed:
            W &= z
            if not W: return z,s
            for x in bits(z):
                if not both[x]&W: z^=1<<x
        for s,trigger,W in extra:
            W &= z
            if not W: z &= ~trigger
            else:
                for x in bits(z&trigger):
                    if not no[x]&W: z^=1<<x
        if old==z: return z,None

CI=[(0,1,i) for i in range(2,6)]
DI=[(a,i,j) for a in (0,1) for i,j in cb(range(2,6),2)]
def game(g,z,ad,root=None):
    n=len(g); allv=(1<<n)-1; full=allv|(z<<n)
    near=[m|1<<i for i,m in enumerate(g)]
    rows=[m|((z&col(n,i))<<n) for i,m in enumerate(near)]+[0]*(1<<n)
    for x in bits(z): rows[n+x]=x|((ad[x]&z)<<n)
    @lru_cache(None)
    def N(t):
        y=0
        for i in bits(t):
            y |= rows[i]
            if y==full: break
        return y
    C=list(rep(range(n),3)); idx={p:j for j,p in enumerate(C)}
    T=[]
    for i,j,k in C:
        s=(1<<i)|(1<<j)|(1<<k)
        T.append((allv&~(near[i]|near[j]|near[k]))|((z&cube(n,s,0))<<n))
    ci=[idx[c] for c in CI]; di=[idx[c] for c in DI]
    nbs=[tuple(bits(m)) for m in near]
    nxt=None; dep=0
    while True:
        if 0 in T: return ('empty',C[T.index(0)],dep),None
        if root is not None and not (T[ci[root-2]]>>12&1):
            return ('root-out',CI[root-2],dep),None
        if nxt is None:
            nxt=[tuple(sorted({idx[tuple(sorted(q))] for q in product(nbs[i],nbs[j],nbs[k])},
                              key=lambda d:T[d].bit_count())) for i,j,k in C]
        reach=[N(t) for t in T]; out=[]
        for j,s in enumerate(T):
            for d in nxt[j]:
                s &= reach[d]
                if not s: break
            out.append(s)
        if out==T: break
        T=out; dep+=1
    if root is None:
        choices=[]
        for c in ci:
            x=T[c]>>n
            for j in bits(T[c]&allv):
                assert z>>near[j]&1
                x|=1<<near[j]
            choices.append(x)
        j=min(range(4),key=lambda i:choices[i].bit_count())
        return ('root-domain',2+j),choices[j]
    return ('open',dep),([T[c] for c in ci],[T[d] for d in di],rows)

def joint(g,root,data,ad,no):
    # Arc consistency for ALL 12*5 existential slots: one first reply and
    # four reverse replies per destination. Every pair of slots must coexist.
    # Reuse is represented by the diagonal of the coexistence relation.
    # Projection here is only a rejection test, never a positive certificate.
    R,D,rows=data
    n=len(g); allv=(1<<n)-1
    dom=[]; parent=[]
    for d in D:
        j=len(dom); dom.append(d&rows[12]); parent.append(-1)
        for t in R: dom.append(t); parent.append(j)
    @lru_cache(None)
    def support(t,edge):
        y=0
        for u in bits(t):
            if edge: y|=rows[u]
            elif u<n: return (allv|(U(n)<<n))
            else: y|=allv|((ad[u-n]|no[u-n])<<n)
        return y
    while True:
        old=dom.copy()
        for i,t in enumerate(dom):
            if not t: return False,i
            anysup=support(t,False); edgesup=support(t,True)
            for j in range(len(dom)):
                if j==i: continue
                dom[j]&=edgesup if parent[j]==i or parent[i]==j else anysup
        if dom==old: return True,min(x.bit_count() for x in dom)

start=monotonic(); counts=Counter(); ex={}; keep={}; done=0
for (a,b),ws in left.items():
    for w in sorted(ws):
        g=graph(a,b,w)
        z,priv=maximum(a,b,w,legal(g))
        pat=pats(g,4)
        A=relation(12,z,1,pat); B=relation(12,z,0,pat)
        maxpair(A,1,priv); maxpair(B,0,priv)
        err,f,e=constraints(g,z); assert err is None
        z,err=prune(z,f,e,A,B); assert err is None
        why,rr=game(g,z,A)
        if why[0]!='root-domain': continue
        i=why[1]
        perms=[p+tuple(6+j for j in p) for p in sym(a,b) if perm(w,E,p)==w and p[i]==i]
        roots=set(bits(rr)); reps=[]
        while roots:
            r=min(roots); reps.append(r)
            roots-={mask(p[j] for j in bits(r)) for p in perms}
        passed=[]
        for r in reps:
            h=append(g,r)
            # Name an actual winning r (a true twin suffices if it was a seed
            # vertex). Each new type sees r or misses r, with exact P6 tests.
            zz=(B[r]&z)|((A[r]&z)<<4096)
            cut,ff,ee=constraints(h,zz)
            if cut is not None: key='base'; detail=tuple(bits(cut))
            else:
                pat=[(k,l) for k,l in pats(h,4) if l[-1]&4096]
                aa=relation(13,zz,1,pat,A); bb=relation(13,zz,0,pat,B)
                tt,cut=prune(zz,ff,ee,aa,bb)
                if cut is not None: key='minimum'; detail=tuple(bits(cut))
                else:
                    res,data=game(h,tt,aa,i)
                    key=res[0]; detail=res[1:]
                    if key=='open':
                        success,slot=joint(h,i,data,aa,bb)
                        if success: passed.append(r)
                        else: key='joint-empty'; detail=slot
            counts[key]+=1; ex.setdefault(key,(a,b,w,i,r,detail))
        done+=1
        if passed: keep[a,b,w]=(i,passed)
        print("seed",a,b,w,"C",i,"root types/orbits",rr.bit_count(),len(reps),"remaining",passed,flush=True)
        if monotonic()-start>261: break
    if monotonic()-start>261: break
print("processed seeds",done,"root-orbit outcomes",dict(counts),"seconds",round(monotonic()-start,1))
print("examples",ex)
print("remaining seeds",len(keep),keep)
```
