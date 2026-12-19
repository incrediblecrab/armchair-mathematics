```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
c=2
cz=25
mask=190650918209847936|190650918209847968
slots=[(p,s) for p in range(29) for s in (0,1) if mask>>(2*p+s)&1]
target={30:(0,1,2),31:(0,1),32:(0,),33:(0,),34:(0,)}
P=(0,9,1,8,2,7,3,6,4,5)
walks=P,tuple(9-i for i in P)

def ok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c; col=[1]*n
    for i in reversed(range(n-1)):
        row=1
        for j in range(i+1,n):
            if (v[i]<=v[j] if i<split<=j else v[i]>=v[j]):
                a,b=1+col[j],1+row
                if max(a,b)>=10: return False
                row,col[j]=max(row,a),max(col[j],b)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(t<2*i+1 for i,t in enumerate(ones)): continue
    w=bytes(int(j in ones) for j in range(18))
    for k in range(19):
        if not ok(w,k): continue
        u=0
        for a in w[:k]+b'\3'+w[k:]:
            if a not in tr[u]: tr[u][a]=len(tr); tr.append({})
            u=tr[u][a]
words=[]
def join(s,a,b,d):
    if len(s)==28:
        w=s[:c]+s[c+1:]
        if ok(w,c): words.append(w[c:]+b'\3'+w[:c])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if len(s)==c:
        if 3 in A and 3 in B and 3 in D: join(s+b'\3',A[3],B[3],D[3])
        return
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
join(b'',0,0,0)
def proj(w,h): return bytes(a for a in w if a in (h,h+1,3))
opts=[sorted({proj(w,h) for w in words}) for h in (0,1)]
table={(proj(w,0),proj(w,1)):w for w in words}
words=[table[a,b] for a in opts[0] for b in opts[1]]
assert len(words)==len(set(words))==21*46
W=np.array([list(w) for w in words],np.int8).T
nw=len(words)
K=[[[i for i in range(28) if w[i]==h] for h in range(3)] for w in words]

# Fixed identities: core 0..27, outsiders 28..39, each chain in
# natural order. Moving an outsider never renames any core-core edge.
# Compile the complete singleton red-edge sensitivity table for every word.
def singleton(p,side):
    seq=list(range(28)); seq.insert(p,28); n=29; zi=seq.index(cz)
    red=np.zeros((n,n,nw),bool)
    blue=np.zeros_like(red)
    for i,j in combinations(range(n),2):
        u,v=seq[i],seq[j]
        if cz in (u,v):
            if 28 in (u,v): red[i,j]=True
            else: blue[i,j]=True
            continue
        if i<zi<j: u,v=v,u
        if u==28: red[i,j]=(side==0)
        elif v==28: red[i,j]=(side==1)
        else: red[i,j]=W[u]>=W[v]

    L=np.ones((n,n,nw),np.uint8); H=L.copy()
    col=np.ones((n,nw),np.uint8)
    for i in reversed(range(n-1)):
        row=np.ones(nw,np.uint8)
        for j in range(i+1,n):
            L[i,j]=col[j]; H[i,j]=row
            np.maximum(row,(1+L[i,j])*red[i,j],out=row)
            np.maximum(col[j],(1+H[i,j])*red[i,j],out=col[j])
    valid=np.ones(nw,bool)
    col.fill(1)
    for i in range(n-1):
        row=np.ones(nw,np.uint8)
        for j in reversed(range(i+1,n)):
            forced=(row+L[i,j]>=10)|(col[j]+H[i,j]>=10)
            valid &= ~(forced&red[i,j])
            blue[i,j] |= forced
            a=(1+col[j])*red[i,j]; b=(1+row)*red[i,j]
            np.maximum(row,a,out=row); np.maximum(col[j],b,out=col[j])
    for h in range(3):
        side_ids=[q for q in range(28) if q!=cz and
                  (((q-p<0)^((q<cz)!=(p<=cz)))==(side==0))]
        valid &= (W[side_ids]==h).any(axis=0) if side_ids else False
    inv={v:i for i,v in enumerate(seq)}
    def val(u,v):
        i,j=sorted((inv[u],inv[v]))
        return blue[i,j].astype(np.int8)-red[i,j].astype(np.int8)
    return valid,[val(q,28) for q in range(28)],{(u,v):val(u,v) for u,v in combinations(range(28),2)}
single={t:singleton(*t) for t in slots}
hist=[sum(int(single[t][0][i]) for t in slots) for i in range(nw)]
assert min(hist)>0
print("cut 2 recomputed singleton histogram",np.unique(hist,return_counts=True),flush=True)

# Exact K9+x path clauses in core-position identities. An obligation is
# associated with the set of words giving that particular neighbor clause.
def obligations(p,iscore):
    D=defaultdict(list)
    for i,cliques in enumerate(K):
        req=set()
        for ids in cliques:
            if iscore and p in ids: continue
            r=sum(q<p for q in ids)
            for walk in walks:
                j=walk.index(r)
                ns=[walk[t] for t in (j-1,j+1) if 0<=t<10]
                req.add(tuple(sorted(ids[v-(v>r)] for v in ns)))
        for ns in req: D[ns].append(i)
    return [(ns,np.isin(np.arange(nw),ind)) for ns,ind in D.items()]
obl={key:obligations(*key) for key in
     {(i,True) for i in range(28)}|{(p,False) for p,s in slots}}

def build(z,ks):
    n=40; F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1; return nv
    def add(*xs):
        if 1 not in xs:
            F.append([x for x in xs if x!=-1])
    @lru_cache(None)
    def oc(a):
        if not a: return -1
        if 1 in a or any(-v in a for v in a): return 1
        if len(a)==1: return next(iter(a))
        v=var(); add(-v,*a)
        for t in a: add(-t,v)
        return v
    def Or(xs): return oc(frozenset(xs)-{-1})
    def And(*xs): return -Or(-x for x in xs)
    def flags(ks):
        ks=list(ks)
        if len(ks)==1: return {ks[0]:1}
        f={k:var() for k in ks}; add(*f.values())
        for a,b in combinations(f.values(),2): add(-a,-b)
        return f
    A,B=[list(flags(range(len(x))).values()) for x in opts]
    @lru_cache(None)
    def rect(raw):
        arr=np.frombuffer(raw,np.uint8).reshape(len(A),len(B))
        buckets=defaultdict(list)
        for j,row in enumerate(arr):
            if row.any(): buckets[row.tobytes()].append(j)
        return Or(And(1 if len(js)==len(A) else Or(A[j] for j in js),
                      1 if all(bs) else Or(B[j] for j,v in enumerate(bs) if v))
                  for bs,js in buckets.items())
    def member(arr): return rect(arr.astype(np.uint8,copy=False).tobytes())

    # Pre/post counts fix z exactly; ks bounds the number in front of
    # the middle core vertex. No order inside a run at the cut is identified.
    early=z-cz
    dom=[]
    for a in range(12):
        ts=[t for t in slots if ((t[0]<=cz)==(a<early)) and
            ((t[0]<=11 and a<max(ks)) or (t[0]>11 and a>=min(ks)))]
        dom.append(flags(ts))
    for i in range(11):
        for (p,s),u in dom[i].items():
            for (q,t),v in dom[i+1].items():
                if p>q: add(-u,-v)
    def infront(a):
        return Or(v for (p,s),v in dom[a].items() if p<=11)
    spl={k:And(infront(k-1) if k else 1,-infront(k) if k<12 else 1) for k in ks}
    add(*spl.values())

    lt={}
    for i,j in combinations(range(n),2):
        if j<28 or i>=28: v=1
        else: v=Or(q for (p,s),q in dom[j-28].items() if i<p)
        lt[i,j]=v; lt[j,i]=-v
    E={}
    for i,j in combinations(range(n),2):
        if j<28:
            if cz in (i,j): e=1
            else:
                u,v=(j,i) if i<cz<j else (i,j)
                red=W[u]>=W[v]
                if red.all(): e=-1
                else:
                    e=var()
                    add(-member(red),-e)
        elif i==cz: e=-1
        else: e=var()
        E[i,j]=E[j,i]=e

    # Singleton implications. Record core-core blue edges common to all
    # viable slots of a given word, and all guarded outsider-core colors.
    for i,j in combinations(range(28),2):
        req=np.logical_and.reduce([~single[t][0] | (single[t][2][i,j]==1) for t in slots])
        add(-member(req),E[i,j])
    for i in range(28):
        for ns,arr in obl[i,True]:
            add(-member(arr),*(E[i,j] for j in ns))
    for x,ds in enumerate(dom,28):
        for t,u in ds.items():
            valid,ex,ec=single[t]
            add(-u,member(valid))
            for j in range(28):
                for v in (-1,1):
                    add(-u,-member(ex[j]==v),v*E[x,j])
            for ns,arr in obl[t[0],False]:
                add(-u,-member(arr),*(E[x,j] for j in ns))
    for i,j in combinations(range(28,40),2):
        for (p,s),u in dom[i-28].items():
            for (q,t),v in dom[j-28].items():
                rev=p<=cz<q
                if (s,t)==((1,0) if rev else (0,1)): add(-u,-v,-E[i,j])

    # Edge-exact red path states. D[i,j,d] is an inward path whose
    # first two vertices are i,j; d=1 means i<j. Only the relation
    # between i and the third vertex is needed in the recurrence.
    D={}
    for (i,j),e in E.items():
        for d in (0,1):
            o=lt[i,j] if d else lt[j,i]
            v=And(-e,o)
            if v!=-1: D[i,j,d]=v
    for length in range(3,11):
        T={}
        for (i,j),e in E.items():
            if e==1: continue
            for d in (0,1):
                if (lt[i,j] if d else lt[j,i])==-1: continue
                a=Or(And(v,lt[i,k] if d else lt[k,i])
                     for k in range(n) if k!=i and k!=j
                     and (v:=D.get((j,k,1-d),-1))!=-1)
                if length==10: add(e,-a)
                elif a!=-1: T[i,j,d]=And(-e,a)
        D=T

    cyc={}
    for a,b,d in combinations(range(n),3):
        p,q,r=lt[a,b],lt[b,d],lt[d,a]
        f=Or((And(p,q),And(q,r),And(r,p)))
        for i,k,j in ((a,b,d),(b,d,a),(d,a,b)):
            cyc[i,k,j]=f; cyc[j,k,i]=-f
    two={}
    for i,j in E:
        ab={(E[i,k],E[k,j],cyc[i,k,j]) for k in range(n) if k not in (i,j)}
        ab=[t for t in ab if -1 not in t]
        f=1 if (1,1,1) in ab else var() if ab else -1
        two[i,j]=f
        for a,b,t in ab: add(-a,-b,-t,f)
    for a,b,d in combinations(range(n),3):
        for i,k,j in ((a,b,d),(b,d,a),(d,a,b),(d,b,a),(b,a,d),(a,d,b)):
            add(-cyc[i,k,j],-two[i,k],-two[k,j],-E[j,i])
    def cap(xs,k,enc):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv); F.extend(f.clauses)
    for i in range(n): cap([E[i,j] for j in range(n) if j!=i],27,EncType.seqcounter)
    cap([-E[i,j] for i,j in combinations(range(n),2)],284,EncType.cardnetwrk)
    return F,E,lt,spl

def verify(m):
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(red(k,j,t-1,1) for k in range(i+1,j))
        return sum(red(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    return I,R,C

done=[]; limited=[]; found=False
for z in [32,33,34,31,30]:
    if monotonic()-start>250: break
    t0=monotonic()
    F,E,lt,spl=build(z,target[z])
    with Solver(name='cadical195',bootstrap_with=F) as s:
        for k,ev in sorted(spl.items(),reverse=True):
            end=min(start+260,monotonic()+(48 if len(spl)==1 else 28))
            ans=None
            while ans is None and monotonic()<end:
                s.conf_budget(3500); ans=s.solve_limited(assumptions=[ev])
            if ans:
                model=set(s.get_model())
                order=sorted(range(40),key=lambda i:sum(lt[j,i] in model for j in range(40) if j!=i))
                assert all(lt[u,v] in model for u,v in combinations(order,2))
                m=[sum(1<<j for j,y in enumerate(order) if x!=y and E[x,y] in model) for x in order]
                ct=verify(m); print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
                assert ct==(0,0,0)
                found=True; break
            if ans is False: done.append((z,k)); s.add_clause([-ev])
            else: limited.append((z,k))
            print("two-chain cut 2 anchor/split",z,k,"status",ans,"clauses",len(F),
                  "conflicts",s.accum_stats()["conflicts"],"elapsed",round(monotonic()-start,1),flush=True)
    if found: break
allcases={(z,k) for z,ks in target.items() for k in ks}
new=1932 if set(done)==allcases else 0
print("exhausted",done,"timed out",limited,"unattempted",sorted(allcases-set(done)-set(limited)),
      "cumulative exhausted word-cuts",16956+new,"remaining",8280-new)
```
