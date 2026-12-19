```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
masks={0:168110929840439978,1:186142920535966376,
       2:190650918209847936|190650918209847968}
outstanding={
    2:{31:[0]},
    1:{27:[1],28:[0,1,2],29:list(range(4)),30:list(range(5)),
       31:list(range(6)),32:list(range(6)),33:list(range(6)),
       34:list(range(6)),35:list(range(7)),36:list(range(7)),
       37:list(range(7)),38:list(range(8))},
    0:{z:list(range(z-27+1)) for z in range(29,40)}}
outstanding[0][39].remove(0)

def coreok(w,c):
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
    if any(v<2*i+1 for i,v in enumerate(ones)): continue
    w=bytes(int(j in ones) for j in range(18))
    for c in range(19):
        if not coreok(w,c): continue
        u=0
        for a in w[:c]+b'\3'+w[c:]:
            if a not in tr[u]: tr[u][a]=len(tr); tr.append({})
            u=tr[u][a]
groups=defaultdict(list)
def join(s,a,b,d):
    if len(s)==28:
        c=s.index(3)
        if c in masks:
            w=s[:c]+s[c+1:]
            if coreok(w,c): groups[c].append(w[c:]+b'\3'+w[:c])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
    if len(s)<=2 and 3 not in s and 3 in A and 3 in B and 3 in D:
        join(s+b'\3',A[3],B[3],D[3])
join(b'',0,0,0)
assert [len(groups[c]) for c in range(3)]==[2116,1058,966]

P=(0,9,1,8,2,7,3,6,4,5)
walks=P,tuple(9-i for i in P)
@lru_cache(None)
def prepare(c):
    cz=27-c; mid=13-c
    slots=[(p,s) for p in range(29) for s in (0,1) if masks[c]>>(2*p+s)&1]
    assert all((s==1)==(p<=mid or p>cz) for p,s in slots)
    # In anchor order every later-only outsider precedes every earlier-only outsider.
    assert max((c+p)%28 for p,s in slots if s)==0 or (
        max((c+p)%28 for p,s in slots if s)<min((c+p)%28 for p,s in slots if not s))
    pairs=[sorted({bytes(v for v in w if v in (h,h+1,3)) for w in groups[c]}) for h in (0,1)]
    idx={tuple(bytes(v for v in w if v in (h,h+1,3)) for h in (0,1)):w for w in groups[c]}
    words=[idx[a,b] for a in pairs[0] for b in pairs[1]]
    assert len(words)==len(set(words))==len(groups[c])
    W=np.array([list(w) for w in words],np.int8).T
    one={}
    for p,s in slots:
        seq=list(range(28)); seq.insert(p,28); zi=seq.index(cz)
        n=29; N=len(words); red=np.zeros((n,n,N),bool); blue=np.zeros_like(red)
        for i,j in combinations(range(n),2):
            u,v=seq[i],seq[j]
            if cz in (u,v):
                if 28 in (u,v): red[i,j]=True
                else: blue[i,j]=True
            else:
                if i<zi<j: u,v=v,u
                if u==28: red[i,j]=(s==0)
                elif v==28: red[i,j]=(s==1)
                else: red[i,j]=W[u]>=W[v]
        L=np.ones((n,n,N),np.uint8); H=L.copy(); col=np.ones((n,N),np.uint8)
        for i in reversed(range(n-1)):
            row=np.ones(N,np.uint8)
            for j in range(i+1,n):
                L[i,j]=col[j]; H[i,j]=row
                np.maximum(row,(1+L[i,j])*red[i,j],out=row)
                np.maximum(col[j],(1+H[i,j])*red[i,j],out=col[j])
        valid=np.ones(N,bool); col.fill(1)
        for i in range(n-1):
            row=np.ones(N,np.uint8)
            for j in reversed(range(i+1,n)):
                forced=(row+L[i,j]>=10)|(col[j]+H[i,j]>=10)
                valid &= ~(forced&red[i,j]); blue[i,j]|=forced
                a=(1+col[j])*red[i,j]; b=(1+row)*red[i,j]
                np.maximum(row,a,out=row); np.maximum(col[j],b,out=col[j])
        for h in range(3):
            loc=[q for q in range(28) if q!=cz and (((q<p)^((q<cz)!=(p<=cz)))==(s==0))]
            valid &= (W[loc]==h).any(0) if loc else False
        def value(u,v):
            i,j=sorted((seq.index(u),seq.index(v)))
            return blue[i,j].astype(np.int8)-red[i,j].astype(np.int8)
        one[p,s]=valid,[value(q,28) for q in range(28)],{ij:value(*ij) for ij in combinations(range(28),2)}
    ob=defaultdict(lambda:defaultdict(list))
    for i,w in enumerate(words):
        K=[[j for j,h0 in enumerate(w) if h0==h] for h in range(3)]
        for p,iscore in {(p,False) for p,s in slots}|{(p,True) for p in range(28)}:
            req=set()
            for ids in K:
                if iscore and p in ids: continue
                r=sum(q<p for q in ids)
                for walk in walks:
                    j=walk.index(r)
                    ns=[walk[t] for t in (j-1,j+1) if 0<=t<10]
                    req.add(tuple(sorted(ids[v-(v>r)] for v in ns)))
            for ns in req: ob[p,iscore][ns].append(i)
    for k in ob:
        ob[k]=[(ns,np.isin(np.arange(len(words)),v)) for ns,v in ob[k].items()]
    return slots,pairs,W,one,ob

def build(c,z,k):
    cz=27-c; mid=13-c; early=z-cz
    slots,pairs,W,one,ob=prepare(c)
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1; return nv
    def add(*xs):
        if 1 not in xs: F.append([x for x in xs if x!=-1])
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
    A,B=[list(flags(range(len(x))).values()) for x in pairs]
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
    dom=[flags(t for t in slots if (t[0]<=mid)==(a<k) and (t[0]<=cz)==(a<early)) for a in range(12)]
    if not all(dom): return [[]],{},[]
    for i in range(11):
        for (p,s),u in dom[i].items():
            for (q,t),v in dom[i+1].items():
                if p>q: add(-u,-v)
    E={}
    for i,j in combinations(range(40),2):
        if j<28:
            if cz in (i,j): e=1
            else:
                u,v=(j,i) if i<cz<j else (i,j)
                red=W[u]>=W[v]
                if red.all(): e=-1
                else:
                    e=var(); add(-member(red),-e)
                    req=np.logical_and.reduce([~one[t][0] | (one[t][2][i,j]==1) for t in slots])
                    add(-member(req),e)
        elif i==cz: e=-1
        else: e=var()
        E[i,j]=E[j,i]=e
    for i in range(28):
        for ns,arr in ob[i,True]: add(-member(arr),*(E[i,j] for j in ns))
    for x,ds in enumerate(dom,28):
        for t,u in ds.items():
            valid,ex,ec=one[t]; add(-u,member(valid))
            for j in range(28):
                for v in (-1,1): add(-u,-member(ex[j]==v),v*E[x,j])
            for ns,arr in ob[t[0],False]: add(-u,-member(arr),*(E[x,j] for j in ns))

    # Canonical BLUE order: core in anchor order, then E in anchor order,
    # then L in anchor order. A selected core run is between the last L
    # and the first E, because its incident blue edges go to the chosen
    # side. Thus each forbidden canonical perimeter is an actual perimeter;
    # core-only and outsider-only cyclic orders are unchanged.
    canon=list(range(cz+1,28))+list(range(cz))+list(range(28+k,40))+list(range(28,28+k))
    assert len(canon)==39 and len(set(canon))==39
    two={}
    for i in range(39):
        for d in range(1,39):
            j=(i+d)%39
            paths={(E[canon[i],canon[t]],E[canon[t],canon[j]])
                   for x in range(1,d) for t in [(i+x)%39]}
            paths={t for t in paths if -1 not in t}
            f=1 if (1,1) in paths else var() if paths else -1
            two[i,j]=f
            for a,b in paths: add(-a,-b,f)
    for i,h,j in combinations(range(39),3):
        for a,b,d in ((i,h,j),(h,j,i),(j,i,h)):
            add(-E[canon[d],canon[a]],-two[a,b],-two[b,d])

    # Exact physical vertex identities, retaining both sides of the cut.
    pos=[{} for _ in range(40)]
    for a,ds in enumerate(dom):
        for (p,s),v in ds.items():
            assert 28+a not in pos[p+a]
            pos[p+a][28+a]=v
    for p in range(28):
        le=[1]+[Or(v for (q,s),v in ds.items() if q<=p) for ds in dom]+[-1]
        for a in range(13):
            v=And(le[a],-le[a+1])
            if v!=-1: pos[p+a][p]=v
    for ps in pos:
        add(*ps.values())
        for a,b in combinations(ps.values(),2): add(-a,-b)
    # Channel only the implication needed by the physical red interval DP.
    red={}
    for i,j in combinations(range(40),2):
        terms=[(a,b,E[u,v]) for u,a in pos[i].items() for v,b in pos[j].items() if u!=v]
        vals={e for a,b,e in terms}
        if len(vals)==1: f=-next(iter(vals))
        else:
            f=var()
            for a,b,e in terms: add(-a,-b,e,f)
        red[i,j]=f
    def ext(carry,r,prev,ban):
        if ban:
            add(-r,-prev); return -1
        if carry==1 or r==prev==1: return 1
        if -1 in (r,prev) or r==-prev: return carry
        if carry==-1 and r==1: return prev
        if carry==-1 and prev==1: return r
        v=var(); add(-carry,v); add(-r,-prev,v)
        return v
    L,H={},{}
    for width in range(1,40):
        for i in range(40-width):
            j=i+width; r=red[i,j]
            for t in range(2,min(10,width+1)+1):
                L[t,i,j]=ext(L.get((t,i,j-1),-1),r,1 if t==2 else H[t-1,i+1,j],t==10)
                H[t,i,j]=ext(H.get((t,i+1,j),-1),r,1 if t==2 else L[t-1,i,j-1],t==10)
    def cap(xs,k,enc):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv); F.extend(f.clauses)
    for i in range(40): cap([E[i,j] for j in range(40) if j!=i],27,EncType.seqcounter)
    cap([-E[i,j] for i,j in combinations(range(40),2)],284,EncType.cardnetwrk)
    return F,E,pos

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

done=set(); timeouts=[]; found=False
for c in [2,1,0]:
    cases=[(z,k) for z,ks in outstanding[c].items() for k in ks]
    cases.sort(key=lambda t:(-t[1],t[0]))
    for z,k in cases:
        if monotonic()-start>252: break
        t0=monotonic(); F,E,pos=build(c,z,k)
        with Solver(name='cadical195',bootstrap_with=F) as s:
            ans=None; end=min(start+259,t0+(110 if c==2 else 13))
            while ans is None and monotonic()<end:
                s.conf_budget(3500); ans=s.solve_limited()
            if ans:
                model=set(s.get_model())
                seq=[next(v for v,t in ps.items() if t in model) for ps in pos]
                assert len(set(seq))==40
                m=[sum(1<<j for j,y in enumerate(seq) if x!=y and E[x,y] in model) for x in seq]
                ct=verify(m); print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
                assert ct==(0,0,0)
                found=True
            elif ans is False: done.add((c,z,k))
            else: timeouts.append((c,z,k))
            print("canonical blue / physical red",c,z,k,"status",ans,"conflicts",s.accum_stats()['conflicts'],
                  "clauses",len(F),"seconds",round(monotonic()-t0,1),"elapsed",round(monotonic()-start,1),flush=True)
        if found: break
    if found or monotonic()-start>252: break
closed=[c for c,g in outstanding.items() if all((c,z,k) in done for z,ks in g.items() for k in ks)]
new=2*sum(len(groups[c]) for c in closed)
print("completed cuts",closed,"cumulative exhausted word-cuts",16956+new,"remaining",8280-new,
      "new exhausted splits",sorted(done),"timeouts",timeouts)
```
