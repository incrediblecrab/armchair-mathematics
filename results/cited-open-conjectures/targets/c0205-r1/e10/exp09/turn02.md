```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def tr(r):
    t=[0]*len(r)
    for u,a in enumerate(r):
        for v in bits(a): t[v]|=1<<u
    return tuple(t)
def reach(r,u,allow):
    f=(1<<u)&allow
    s=f
    while f:
        t=0
        for v in bits(f): t|=r[v]
        f=t&allow&~s
        s|=f
    return s
seed=(394,457,56,387,97,22,52,84,100)
def priv(r):
    return all(min(a,b)>=3 and max(a,b)>=4 for a,b in
               [(r[i].bit_count()+(i==3),t.bit_count()+(i==2))
                for i,t in enumerate(tr(r)) if i>=2])
V=[]
for rev,A in enumerate((seed,tr(seed))):
    for p,q in permutations(range(7),2):
        names=[p,q,8,7]+[v for v in range(7) if v not in (p,q)]
        r=[sum(1<<names.index(v) for v in bits(A[u])) for u in names]
        avail=((r[0]>>1)&1)|((r[1]&1)<<1)
        r[0]&=~3; r[1]&=~3
        opt=[]
        for u,a in enumerate(r):
            for v in bits(a):
                s=r[:]; s[u]^=1<<v
                if priv(s): opt.append((u,v))
        for m in range(1<<len(opt)):
            s=r[:]
            for i in bits(m):
                u,v=opt[i]; s[u]^=1<<v
            if priv(s) and reach(s,2,508)==508 and reach(tr(s),3,508)==508:
                V.append((tuple(s),avail,(rev,p,q,tuple((names[opt[i][0]],names[opt[i][1]]) for i in bits(m)))))
N=len(V)
assert N==144

# Transfer bits in order: p->q, q->p, p->end, q->end,
# start->p, start->q, start->end. No gate may be an internal vertex.
def signature(r,deleted):
    keep=508&~deleted
    rr=tr(r)
    def fromgate(i):
        todo=r[i]&keep
        s=0
        while todo:
            s|=todo; z=0
            for v in bits(todo): z|=r[v]
            todo=z&keep&~s
        return s
    P,Q=fromgate(0),fromgate(1)
    E=reach(r,2,keep)
    flags=(P&rr[1],Q&rr[0],P&8,Q&8,E&rr[0],E&rr[1],E&8)
    return sum(int(bool(x))<<i for i,x in enumerate(flags))
@lru_cache(None)
def compose(x,y):
    a,b,c,d,e,f,g=[bool(x&(1<<i)) for i in range(7)]
    h,i,j,k,l,m,n=[bool(y&(1<<i)) for i in range(7)]
    return sum(int(bool(v))<<t for t,v in enumerate((
        a or h or (c and m), b or i or (d and l),
        j or (c and n), k or (d and n), e or (g and l),
        f or (g and m), g and n)))
def mins(seq):
    seq=set(seq)
    return tuple(sorted(x for x in seq if not any(z!=x and z&x==z for z in seq)))
def profile(r):
    return tuple(mins(signature(r,sum(1<<i for i in s))
                      for s in combinations(range(2,9),j)) for j in range(3))
@lru_cache(None)
def exterior(x,y):
    return tuple(mins(compose(a,b) for k in range(j+1)
                      for a in x[k] for b in y[j-k]) for j in range(3))
prof=[profile(r) for r,_,_ in V]
ctx=[]; cid={}; C=np.zeros((N,N),dtype=int)
for i in range(N):
    for j in range(N):
        z=exterior(prof[i],prof[j])
        if z not in cid: cid[z]=len(ctx); ctx.append(z)
        C[i,j]=cid[z]
print("variants, sector profiles, two-sector exterior profiles:",N,len(set(prof)),len(ctx),flush=True)

# Exact path tests, bit-parallel over all deletions of local vertices.
def tests(n):
    S=[s for k in range(3) for s in combinations(range(n),k)]
    alive=[0]*n; root=[0]*n
    for j,s in enumerate(S):
        live=[v for v in range(n) if v not in s]
        for v in live: alive[v]|=1<<j
        root[live[0]]|=1<<j
    budgets=[sum(1<<i for i,s in enumerate(S) if len(s)<=k) for k in range(3)]
    return S,alive,root,budgets
S,A,R,B=tests(9)
def spread(r,start,alive):
    seen=start[:]; active=sum(1<<i for i,v in enumerate(start) if v)
    while active:
        b=active&-active; active-=b; u=b.bit_length()-1
        for v in bits(r[u]):
            d=seen[u]&alive[v]&~seen[v]
            if d:
                seen[v]|=d; active|=1<<v
    return seen
def strongbad(r,alive,root):
    bad=0
    for t in (r,tr(r)):
        for a,b in zip(alive,spread(t,root,alive)): bad|=a&~b
    return bad
def bypassbad(r,u,v,alive):
    start=[0]*len(r); start[u]=alive[u]
    return (alive[u]&alive[v])&~spread(r,start,alive)[v]

virtual=((0,1),(1,0),(0,2),(1,2),(3,0),(3,1),(3,2))
@lru_cache(None)
def local(i,g,mask):
    base,_,_=V[i]
    r=list(base)
    if g&1: r[0]|=2
    if g&2: r[1]|=1
    extra=[0]*9
    for k in bits(mask):
        u,v=virtual[k]; extra[u]|=1<<v
    whole=tuple(a|b for a,b in zip(r,extra))
    fail=strongbad(whole,A,R)
    # Bits 9*u+v encode removable arcs. Only include real arcs of this sector.
    removable=[0]*3
    t=tr(base)
    for u,a in enumerate(r):
        if u>=2 and base[u].bit_count()+(u==3)==3: continue
        for v in bits(a):
            if v>=2 and t[v].bit_count()+(v==2)==3: continue
            if extra[u]&(1<<v): bad=0
            else:
                h=list(whole); h[u]^=1<<v
                bad=bypassbad(h,u,v,A)
            for k in range(3):
                if not bad&B[k]: removable[k]|=1<<(9*u+v)
    return fail,removable
M=len(ctx)
tables=[]
for g in range(4):
    strong=np.ones((N,M),dtype=bool)
    cnt=np.zeros((N,M),dtype=np.int16)
    gates=np.zeros_like(cnt)
    for i in range(N):
        for k,ext in enumerate(ctx):
            rem=(1<<81)-1
            for j,masks in enumerate(ext):
                for m in masks:
                    fail,h=local(i,g,m)
                    if fail&B[2-j]: strong[i,k]=False
                    rem &= h[2-j]
            gate=rem&((1<<1)|(1<<9))
            cnt[i,k]=(rem^gate).bit_count(); gates[i,k]=gate.bit_count()
    tables.append((strong,cnt,gates))
print("cached (local, gate-mask, exterior-mask) evaluations:",local.cache_info().currsize,flush=True)

# Enumerate all ordered choices, retaining descriptor multiplicity, not quotienting by rotations.
I,J=np.indices((N,N))
av=np.array([v[1] for v in V])
deg=np.array([[r[0].bit_count(),r[1].bit_count(),tr(r)[0].bit_count(),tr(r)[1].bit_count()]
              for r,_,_ in V])
hist=Counter(); counts=Counter(); best=None
for i in range(N):
    ext0=C; ext1=C[:,i][None,:]; ext2=C[i,:][:,None]
    for g,(strong,cnt,gate) in enumerate(tables):
        valid=(g&~(av[i]|av[:,None]|av[None,:]))==0
        counts["labelled spanning thinnings (private degree filter)"]+=int(valid.sum())
        d=deg[i]+deg[:,None,:]+deg[None,:,:]+np.array([g&1,g>>1,g>>1,g&1])
        valid &= (d.min(axis=2)>=3)&((d[:,:,0]>3)|(d[:,:,2]>3))&((d[:,:,1]>3)|(d[:,:,3]>3))
        counts["all degree filters"]+=int(valid.sum())
        valid &= strong[i,ext0]&strong[I,ext1]&strong[J,ext2]
        if not valid.any(): continue
        # The three bridges are nonremovable at S={p,q}.
        assert np.all((gate[i,ext0]==gate[I,ext1])[valid])
        assert np.all((gate[i,ext0]==gate[J,ext2])[valid])
        rem=cnt[i,ext0]+cnt[I,ext1]+cnt[J,ext2]+gate[i,ext0]
        vals,mults=np.unique(rem[valid],return_counts=True)
        hist.update({int(v):int(m) for v,m in zip(vals,mults)})
        low=int(vals[0])
        if best is None or low<best[0]:
            j,k=np.argwhere(valid&(rem==low))[0]
            best=(low,i,int(j),int(k),g)
print("exhaustive counts",dict(counts),"strong and no (3,3)",sum(hist.values()),"hist",sorted(hist.items()))
low,i,j,k,g=best
r=[0]*23
if g&1: r[0]|=2
if g&2: r[1]|=1
for a,vid in enumerate((i,j,k)):
    f=[0,1]+list(range(2+7*a,9+7*a))
    for u,row in enumerate(V[vid][0]):
        for v in bits(row): r[f[u]]|=1<<f[v]
    r[f[3]]|=1<<(2+7*((a+1)%3))
ss,aa,rr,_=tests(23)
assert len(ss)==277 and not strongbad(r,aa,rr)
t=tr(r); h=[]; crit={}
for u,row in enumerate(r):
    for v in bits(row):
        if row.bit_count()>3 and t[v].bit_count()>3:
            h.append((u,v)); s=r[:]; s[u]^=1<<v
            bad=bypassbad(s,u,v,aa)
            if bad: crit[u,v]=ss[(bad&-bad).bit_length()-1]
assert len(h)-len(crit)==low
print("minimum",low,"desc",[V[z][2] for z in (i,j,k)],"gate mask",g,
      "rows",r,"arcs",sum(x.bit_count() for x in r),"heavy",len(h),
      "separators",sorted(crit.items()),"removable",sorted(set(h)-crit.keys()))
```
