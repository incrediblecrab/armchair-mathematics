```python
from itertools import combinations as cb, permutations, product, combinations_with_replacement as rep
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(s): return sum(1<<i for i in s)
def U(n): return (1<<(1<<n))-1
@lru_cache(None)
def col(n,i):
    d=1<<i
    return (((1<<d)-1)<<d)*(U(n)//((1<<(2*d))-1))
@lru_cache(36000)
def cube(n,s,x):
    z=U(n)
    for i in bits(s): z &= col(n,i) if x>>i&1 else ~col(n,i)
    return z
E=list(cb(range(6),2)); F=list(cb(range(4),2))
def shore(a,b):
    return mask(h for h,(i,j) in enumerate(E) if i<2<=j or j<2 and a or i>=2 and b>>F.index((i-2,j-2))&1)
def graph(q):
    g=[0]*12
    for h,(i,j) in enumerate(E):
        if q>>h&1: g[i]|=1<<j; g[j]|=1<<i
    for i in range(6): g[i]|=1<<(6+i); g[6+i]|=1<<i
    return g
def append(g,x): return [v|(((x>>i)&1)<<len(g)) for i,v in enumerate(g)]+[x]
def im(x,p): return mask(p[i] for i in bits(x))
def ep(x,p): return mask(E.index(tuple(sorted((p[i],p[j])))) for h in bits(x) for i,j in [E[h]])
def domains(q):
    out={}
    for a,b,i,L in [(0,63,2,[8,24,56,520]),(1,31,4,[4,12,32,260,2080]),(1,63,2,[8,24,56,520])]:
        qq=shore(a,b)
        for p in permutations(range(6)):
            if ep(qq,p)!=q: continue
            s=im(3|(1<<i),p)
            R=out.setdefault(s,set())
            R.update(im(x,p+tuple(6+j for j in p)) for x in L)
    # Unions over relabellings above are deliberately permissive. All masks
    # of size >=2 on Q still miss P; singleton masks see at most their own p_i.
    assert all(not x>>6 or (x>>6)==(x&63) and (x&63).bit_count()==1 for R in out.values() for x in R)
    return out

one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in (0,1)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(t)) for t in zip(p,p[1:])}
    for k in (4,5):
        h=mask(i for i,e in enumerate(cb(range(k),2)) if e in ed)
        x=mask(i for i in range(k) if (i,k) in ed)
        if k==5: one[h].add(x)
        else: two[int((4,5) in ed)][h][x].add(mask(i for i in range(k) if (i,5) in ed))
def patterns(g,k,last=False):
    n=len(g)
    it=(t+(n-1,) for t in cb(range(n-1),k-1)) if last else cb(range(n),k)
    for t in it:
        h=mask(i for i,(u,v) in enumerate(cb(t,2)) if g[u]>>v&1)
        yield h,[mask(t[i] for i in bits(m)) for m in range(1<<k)]
def legal(g):
    n=len(g); z=U(n)^cube(n,63,0)
    for h,l in patterns(g,5):
        for y in one.get(h,()): z &= ~cube(n,l[-1],l[y])
    return z
@lru_cache(None)
def matches(k,s,x): return tuple(j for j in range(1<<k) if j&s==x)
def relation(g,z,status,parent=None):
    n=len(g); off=1<<(n-1); dlo=[{} for _ in range(64)]
    for h,l in patterns(g,4,parent is not None):
        s=l[-1]; lo=s&63; hi=s>>6
        for x,ys in two[status].get(h,{}).items():
            bad=0
            for y in ys: bad|=cube(n,s,l[y])
            bad &= z
            if not bad: continue
            v=l[x]
            for q in matches(6,lo,v&63):
                k=(hi,v>>6); d=dlo[q]; d[k]=d.get(k,0)|bad
    out=[0]*(1<<n)
    for q,d in enumerate(dlo):
        bad=[0]*(1<<(n-6))
        for (s,v),f in d.items():
            for j in matches(n-6,s,v): bad[j]|=f
        for j,f in enumerate(bad):
            x=q+64*j
            if z>>x&1:
                y=z&~f
                if parent is not None:
                    v=parent[x&(off-1)]; y &= v|(v<<off)
                out[x]=y
    return out

def components(g,s):
    rem=s
    while rem:
        todo=rem&-rem; h=0
        while todo:
            h|=todo; nbr=0
            for i in bits(todo): nbr|=s&~g[i]
            todo=nbr&~h
        yield h
        rem &= ~h
def minimum(g,z,A,B):
    n=len(g); old=(1<<n)-1; fixed=[]; extra=[]
    for k in range(1,6):
        for t in cb(range(n),k):
            s=mask(t); cover=s
            for i in t: cover|=g[i]
            gap=old^cover
            if gap and k==5: continue
            comps=list(components(g,s))
            W=z&cube(n,s,0)
            if not gap and (k<=3 or len(comps)>1):
                if not W: return 0,('set',t)
                fixed.append((t,W))
            if k<5:
                trig=z&cube(n,gap,gap)
                if k>=3 and trig:
                    u=0
                    for c in comps: u|=cube(n,c,c)
                    trig &=u
                if trig: extra.append((trig,W))
    both=[a|b for a,b in zip(A,B)]
    while True:
        prev=z
        for t,W in fixed:
            W &=z
            if not W: return 0,('set',t)
            for x in bits(z):
                if not W&both[x]: z^=1<<x
        for trig,W in extra:
            W &=z
            for x in bits(z&trig):
                if not W&B[x]: z^=1<<x
        if z==prev: return z,None

@lru_cache(None)
def moves(g):
    n=len(g); C=list(rep(range(n),3)); I={t:i for i,t in enumerate(C)}
    nb=[list(bits(v|(1<<j))) for j,v in enumerate(g)]
    nex=[sorted({I[tuple(sorted(p))] for p in product(nb[i],nb[j],nb[k])}) for i,j,k in C]
    return C,I,nex
def analyze(g,z,A,B,dom,known):
    n=len(g); old=(1<<n)-1
    near=[v|1<<j for j,v in enumerate(g)]
    C,I,nex=moves(tuple(g))
    typed=[v&4095 for v in near]
    priv=mask(j for j in range(6,n) if (typed[j]&63).bit_count()==1)
    t0=[]
    for i,j,k in C:
        s=(1<<i)|(1<<j)|(1<<k)
        y=old&~(near[i]|near[j]|near[k])
        t=z&cube(n,s,0)
        if s in dom:
            good=dom[s]
            # Any winning multi-contact is anticomplete to *all* privates:
            # one may choose any private as p_i since the maximum w has no edge.
            # A winning singleton x cannot reply to a reachable constrained
            # opening occupying its own q_i: singles of other labels miss x
            # by w=0, and multi-contacts miss x by the same substitution.
            y=mask(u for u in bits(y) if typed[u] in good and (typed[u]&63).bit_count()>=2 and not g[u]&priv)
            t=mask(x for x in bits(t) if (x&4095) in good and (x&63).bit_count()>=2 and not x&priv)
        t0.append(y|(t<<n))
    for s in dom:
        j=I[tuple(bits(s))]
        for h in range(6):
            if s>>h&1: continue
            assert any(mask(C[d]) in dom and h in C[d] for d in nex[j] if len(set(C[d]))==3)
    rows=[v|((z&col(n,j))<<n) for j,v in enumerate(near)]+[0]*(1<<n)
    for x in bits(z): rows[n+x]=x|((A[x]&z)<<n)
    @lru_cache(None)
    def N(t):
        y=0
        for u in bits(t): y|=rows[u]
        return y
    T=t0; dep=0; known=[(I[c],r) for c,r in known]
    while True:
        if 0 in T: return ('empty',C[T.index(0)],dep),None
        for j,r in known:
            if not T[j]>>r&1: return ('out',C[j],r,dep),None
        R=[N(t) for t in T]; Y=[]
        for j,s in enumerate(T):
            for d in nex[j]:
                s &=R[d]
                if not s: break
            Y.append(s)
        if Y==T: break
        T=Y; dep+=1
    opts=[]
    for d,t in enumerate(T):
        if not t&old: opts.append((t.bit_count(),0,C[d],-1,t>>n))
    for j,r in known:
        for d in nex[j]:
            t=T[d]&rows[r]
            if not t&old: opts.append((t.bit_count(),1,C[d],r,t>>n))
    if not opts: return ('no-new-obligation',dep),None
    k,step,c,r,t=min(opts)
    return ('branch',k,step,c,r,dep),(c,t)

def base(q):
    g=graph(q); z=legal(g)
    for x in bits(z):
        h=x&63
        if h.bit_count()==1 and x>>6&~h: z^=1<<x
    A=relation(g,z,1); B=relation(g,z,0)
    private=[z&cube(12,63,1<<i) for i in range(6)]
    for i,L in enumerate(private):
        other=sum(private)-L
        for x in bits(L): A[x]&=~other
    return g,z,A,B
def node(parent,x,dom,known):
    g,z,A,B=parent; n=len(g)
    assert z>>x&1
    h=append(g,x)
    zz=(B[x]&z)|((A[x]&z)<<(1<<n))
    # Once a named multi-contact is stipulated to win a constrained opening,
    # new private vertices must miss it, whether or not those privates win.
    for c,u in known:
        if len(set(c))==3 and mask(c) in dom:
            assert ((h[u]&63).bit_count()>=2)
            for i in range(6): zz &=~cube(n+1,63|(1<<u),(1<<i)|(1<<u))
    aa=relation(h,zz,1,A); bb=relation(h,zz,0,B)
    zz,err=minimum(h,zz,aa,bb)
    if err: return None,err,None
    why,branch=analyze(h,zz,aa,bb,dom,known)
    return (h,zz,aa,bb),why,branch

start=monotonic()
for a in (0,1):
    q=shore(a,63); dom=domains(q)
    print("Q",a,63,"constrained triples",len(dom),"domain sizes",Counter(map(len,dom.values())),flush=True)
    parent=base(q)
    g,z,A,B=parent; z,err=minimum(g,z,A,B); assert not err
    parent=g,z,A,B
    why,br=analyze(g,z,A,B,dom,[])
    print("base",why, None if not br else list(bits(br[1]))[:30],flush=True)
    for r in (24,56):
        known=[((0,1,2),12)]
        p,why,br=node(parent,r,dom,known)
        print("root",r,why, None if not br else list(bits(br[1]))[:40],flush=True)
        if not br: continue
        c,S=br
        if S.bit_count()>32: continue
        count=Counter(); ex={}; keep=[]
        for x in bits(S):
            if monotonic()-start>248: break
            nxt,reason,more=node(p,x,dom,known+[(c,13)])
            count[reason[0]]+=1; ex.setdefault(reason[0],(x,reason))
            if more: keep.append((x,reason[1],reason[3],list(bits(more[1]))[:8]))
        print("second level",a,r,dict(count),"examples",ex,"branches",keep,flush=True)
print("seconds",round(monotonic()-start,1))
```
