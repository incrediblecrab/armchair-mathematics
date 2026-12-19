```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

start=monotonic()
c=1; cz=26; mid=12
mask=186142920535966376
slots=[(p,s) for p in range(29) for s in (0,1) if mask>>(2*p+s)&1]
# Include the two k=6 cases at 33 and 34: they were still open in turn 7
# but the range(6) entries in turn 13 did not include them.
jobs=[(33,6),(34,6)]+[(j,0) for j in range(38,33,-1)]

def viable(w,c):
    a=w[c:]+w[:c]; n=len(w); split=n-c; col=[1]*n
    for i in reversed(range(n-1)):
        row=1
        for j in range(i+1,n):
            if (a[i]<=a[j] if i<split<=j else a[i]>=a[j]):
                x,y=1+col[j],1+row
                if max(x,y)>=10: return False
                row,col[j]=max(row,x),max(col[j],y)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(v<2*i+1 for i,v in enumerate(ones)):continue
    w=bytes(int(j in ones) for j in range(18))
    for k in range(19):
        if not viable(w,k):continue
        u=0
        for a in w[:k]+b'\3'+w[k:]:
            if a not in tr[u]:tr[u][a]=len(tr);tr.append({})
            u=tr[u][a]
words=[]
def join(s,a,b,d):
    if len(s)==28:
        w=s[:c]+s[c+1:]
        if viable(w,c):words.append(w[c:]+b'\3'+w[:c])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if len(s)==c:
        if 3 in A and 3 in B and 3 in D:join(s+b'\3',A[3],B[3],D[3])
        return
    if 0 in A and 0 in B:join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D:join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D:join(s+b'\2',a,B[1],D[1])
join(b'',0,0,0)
def key(w):return tuple(bytes(a for a in w if a in (h,h+1,3)) for h in (0,1))
tab={key(w):w for w in words}
opts=[sorted({t[h] for t in tab}) for h in (0,1)]
words=[tab[a,b] for a in opts[0] for b in opts[1]]
assert len(set(words))==len(words)==1058
W=np.array([list(w) for w in words],np.int8).T
N=len(words)

def closure(R,B):
    # Across all words simultaneously: if painting an edge red creates
    # either path, force blue; if a four-edge blue arc exists, force red.
    n=len(R); good=np.ones(N,bool)
    while True:
        L=np.ones((n,n,N),np.uint8); H=L.copy(); col=np.ones((n,N),np.uint8)
        for i in reversed(range(n-1)):
            row=np.ones(N,np.uint8)
            for j in range(i+1,n):
                L[i,j]=col[j]; H[i,j]=row
                np.maximum(row,(1+L[i,j])*R[i,j],out=row)
                np.maximum(col[j],(1+H[i,j])*R[i,j],out=col[j])
        col.fill(1)
        for i in range(n-1):
            row=np.ones(N,np.uint8)
            for j in reversed(range(i+1,n)):
                B[i,j]|=(row+L[i,j]>=10)|(col[j]+H[i,j]>=10)
                a=(1+col[j])*R[i,j]; b=(1+row)*R[i,j]
                np.maximum(row,a,out=row); np.maximum(col[j],b,out=col[j])
        bits=np.packbits(B|B.transpose(1,0,2),axis=2,bitorder="little")
        T=np.zeros_like(bits); U=np.zeros_like(T)
        for i in range(n):
            for d in range(2,n):
                j=(i+d)%n; x=(i+np.arange(1,d))%n
                T[i,j]=np.bitwise_or.reduce(bits[i,x]&bits[x,j],axis=0)
        for i in range(n):
            for d in range(4,n):
                j=(i+d)%n; x=(i+np.arange(2,d-1))%n
                U[i,j]=np.bitwise_or.reduce(T[i,x]&T[x,j],axis=0)
        req=np.unpackbits(U|U.transpose(1,0,2),axis=2,bitorder="little")[:,:,:N].astype(bool)
        req&=np.triu(np.ones((n,n),bool),1)[:,:,None]
        good &= ~((R|req)&B).any(axis=(0,1))
        if not ((req&~R)&good).any(): R|=req;break
        R|=req
    return good

def single(p,s):
    seq=list(range(28));seq.insert(p,28); zi=seq.index(cz)
    R=np.zeros((29,29,N),bool);B=np.zeros_like(R)
    for i,j in combinations(range(29),2):
        u,v=seq[i],seq[j]
        if cz in (u,v):
            if 28 in (u,v):R[i,j]=True
            else:B[i,j]=True
        else:
            if i<zi<j:u,v=v,u
            if u==28:R[i,j]=(s==0)
            elif v==28:R[i,j]=(s==1)
            else:R[i,j]=W[u]>=W[v]
    good=closure(R,B)
    for h in range(3):
        q=[q for q in range(28) if q!=cz and (((q<p)^((q<cz)!=(p<=cz)))==(s==0))]
        good&=(W[q]==h).any(0)
    assert good.all()
    def val(u,v):
        i,j=sorted((seq.index(u),seq.index(v)))
        return (R[i,j],B[i,j])
    return {(i,j):val(i,j) for i,j in combinations(range(29),2)}
one={t:single(*t) for t in slots}

def build(z,k):
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1;return nv
    def add(*xs):
        if 1 not in xs:F.append([x for x in xs if x!=-1])
    @lru_cache(None)
    def oc(a):
        if not a:return -1
        if 1 in a or any(-v in a for v in a):return 1
        if len(a)==1:return next(iter(a))
        v=var();add(-v,*a)
        for x in a:add(-x,v)
        return v
    def Or(xs):return oc(frozenset(xs)-{-1})
    def And(*xs):return -Or(-x for x in xs)
    def flags(ks):
        ks=list(ks)
        if len(ks)==1:return {ks[0]:1}
        f={x:var() for x in ks}; add(*f.values())
        for a,b in combinations(f.values(),2):add(-a,-b)
        return f
    A,B=[list(flags(range(len(x))).values()) for x in opts]
    @lru_cache(None)
    def rect(raw):
        ar=np.frombuffer(raw,np.uint8).reshape(len(A),len(B))
        bins=defaultdict(list)
        for j,row in enumerate(ar):
            if row.any():bins[row.tobytes()].append(j)
        return Or(And(1 if len(js)==len(A) else Or(A[j] for j in js),
                      1 if all(bs) else Or(B[j] for j,v in enumerate(bs) if v))
                  for bs,js in bins.items())
    def member(ar):return rect(ar.astype(np.uint8,copy=False).tobytes())
    early=z-cz
    dom=[flags(t for t in slots if (t[0]<=mid)==(a<k) and (t[0]<=cz)==(a<early)) for a in range(12)]
    used={t:Or(ds[t] for ds in dom if t in ds) for t in slots}
    for i in range(11):
        for (p,s),u in dom[i].items():
            for (q,t),v in dom[i+1].items():
                if p>q:add(-u,-v)
    false=np.zeros(N,bool)
    E={}; er={}; eb={}
    for i,j in combinations(range(40),2):
        if j<28: ts=[t for t in slots if used[t]!=-1]; ij=i,j
        elif i<28: ts=list(dom[j-28]);ij=i,28
        else: ts=[];ij=None
        r=np.logical_and.reduce([one[t][ij][0] for t in ts]) if ts else false
        b=np.logical_and.reduce([one[t][ij][1] for t in ts]) if ts else false
        er[i,j],eb[i,j]=r,b
        e=-1 if r.all() else 1 if b.all() else var()
        E[i,j]=e
        if abs(e)>1:
            add(-member(r),-e); add(-member(b),e)
            for t in ts:
                v=used[t] if j<28 else dom[j-28][t]
                add(-v,-member(one[t][ij][0]&~r),-e)
                add(-v,-member(one[t][ij][1]&~b),e)
    def edge(u,v):return E[min(u,v),max(u,v)]

    pos=[{} for _ in range(40)]
    for a,ds in enumerate(dom):
        for (p,s),v in ds.items():pos[p+a][28+a]=v
    for p in range(28):
        le=[1]+[Or(v for (q,s),v in ds.items() if q<=p) for ds in dom]+[-1]
        for a in range(13):
            v=And(le[a],-le[a+1])
            if v!=-1:pos[p+a][p]=v
    for d in pos:
        add(*d.values())
        for a,b in combinations(d.values(),2):add(-a,-b)

    # Joint-word physical implications. For each fixed word intersect
    # over EVERY possible identity pair at these positions; no assumption
    # that the different gaps can be chosen independently is necessary.
    R=np.zeros((40,40,N),bool);B0=np.zeros_like(R)
    terms={}
    for i,j in combinations(range(40),2):
        tt=[(a,b,(min(u,v),max(u,v))) for u,a in pos[i].items() for v,b in pos[j].items()
            if u!=v and not ((u<28)==(v<28) and u>v)]
        assert tt
        terms[i,j]=tt
        R[i,j]=np.logical_and.reduce([er[uv] for a,b,uv in tt])
        B0[i,j]=np.logical_and.reduce([eb[uv] for a,b,uv in tt])
    good=closure(R,B0)
    add(member(good))
    red={}
    for (i,j),tt in terms.items():
        vals={E[uv] for a,b,uv in tt}
        f=1 if (R[i,j]|~good).all() else -1 if (B0[i,j]|~good).all() else (
            -next(iter(vals)) if len(vals)==1 else var())
        red[i,j]=f
        add(-member(R[i,j]&good),f);add(-member(B0[i,j]&good),-f)
        for a,b,uv in tt:
            e=E[uv]
            add(-a,-b,e,f);add(-a,-b,-e,-f)
    def ext(carry,r,prev,ban):
        if ban:add(-r,-prev);return -1
        if carry==1 or r==prev==1:return 1
        if -1 in (r,prev) or r==-prev:return carry
        if carry==-1 and r==1:return prev
        if carry==-1 and prev==1:return r
        v=var();add(-carry,v);add(-r,-prev,v)
        return v
    L,H={},{}
    for w in range(1,40):
        for i in range(40-w):
            j=i+w; r=red[i,j]
            for t in range(2,min(10,w+1)+1):
                L[t,i,j]=ext(L.get((t,i,j-1),-1),r,1 if t==2 else H[t-1,i+1,j],t==10)
                H[t,i,j]=ext(H.get((t,i+1,j),-1),r,1 if t==2 else L[t-1,i,j-1],t==10)
    # Both canonical and actual blue constraints: canonical helps share
    # conflicts between layouts, actual guarantees completeness for SAT.
    def cycles(edge,seq,both):
        n=len(seq);two={}
        for i in range(n):
            for dist in range(1,n if both else n-i):
                j=(i+dist)%n
                ab={(edge(seq[i],seq[h]),edge(seq[h],seq[j])) for x in range(1,dist) for h in [(i+x)%n]}
                ab={p for p in ab if -1 not in p}
                f=1 if (1,1) in ab else var() if ab else -1;two[i,j]=f
                for a,b in ab:add(-a,-b,f)
        for i,h,j in combinations(range(n),3):
            for a,b,d in (((i,h,j),(h,j,i),(j,i,h)) if both else ((i,h,j),)):
                add(-edge(seq[a],seq[d]),-two[a,b],-two[b,d])
    canon=list(range(cz+1,28))+list(range(cz))+list(range(28+k,40))+list(range(28,28+k))
    cycles(edge,canon,False)
    cycles(lambda u,v:-red[min(u,v),max(u,v)],list(range(40)),False)
    def cap(xs,k,enc=EncType.seqcounter):
        nonlocal nv
        k-=xs.count(1);xs=[x for x in xs if abs(x)>1]
        if k<0:F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            F.extend(f.clauses);nv=max(nv,f.nv)
    for i in range(40):
        xs=[-red[min(i,j),max(i,j)] for j in range(40) if i!=j]
        # Central vertices have no remaining degree-27 branch: cut 0,1
        # and their reflections require position 0..10 or 29..39, except
        # for the still-open cut-1 k=6 anchors (33,34 and their mirrors).
        cap(xs,26 if 11<=i<=28 else 27)
    cap([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E,pos,A,B,int(good.sum())

def verify(m):
    def blue(i,j):return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j):return 0
        if t==2:return 1
        if d==0:return sum(red(k,j,t-1,1) for k in range(i+1,j))
        return sum(red(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    return I,R,C

done=[]; partial={};found=False
for z,k in jobs:
    if monotonic()-start>252:break
    t0=monotonic(); F,E,pos,A,B,good=build(z,k)
    with Solver(name='cadical195',bootstrap_with=F) as s:
        def solve(ass,budget):
            s.conf_budget(budget)
            return s.solve_limited(assumptions=ass)
        ans=solve([],16000)
        if ans is None:
            left=[]
            for a,v in enumerate(A):
                if monotonic()-start>257:
                    left+=list(range(a,len(A)));break
                av=solve([v],14000)
                if av is True:ans=True;break
                if av is False:s.add_clause([-v])
                else:left.append(a)
            if ans is not True:
                if not left:ans=False
                else:partial[z,k]=left
        if ans:
            model=set(s.get_model())
            seq=[next(u for u,t in ps.items() if t in model) for ps in pos]
            assert sorted(seq)==list(range(40))
            m=[sum(1<<l for l,v in enumerate(seq) if u!=v and E[min(u,v),max(u,v)] in model) for u in seq]
            ct=verify(m);print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
            assert ct==(0,0,0);found=True
        if ans is False:done.append((z,k))
        print("cut 1",z,k,"words passing physical closure",good,"status",ans,
              "open 01-projection indices",partial.get((z,k),[]),"conflicts",s.accum_stats()['conflicts'],
              "seconds",round(monotonic()-t0,1),"elapsed",round(monotonic()-start,1),flush=True)
    if found:break
new=2116 if set(done)==set(jobs) else 0
print("whole anchor-splits exhausted",done,"partial/time-limited",partial,
      "unattempted",[q for q in jobs if q not in done and q not in partial],
      "cumulative whole word-cuts at least",18888+new,"remaining at most",6348-new)
```
