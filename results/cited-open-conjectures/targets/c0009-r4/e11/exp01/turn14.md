```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
c=1
cz=26
mask=186142920535966376
mid=12
slots=[(p,s) for p in range(29) for s in (0,1) if mask>>(2*p+s)&1]
# Include every previously open (anchor,k); harmless to include closed ones.
anchors={0:list(range(28,39)),1:list(range(27,39)),2:list(range(28,39)),
         3:list(range(34,39)),4:[35]}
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
    if any(v<2*i+1 for i,v in enumerate(ones)): continue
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
assert len(set(words))==len(words)==1058
W=np.array([list(w) for w in words],np.int8).T
N=len(words)
print("cut",c,"pair languages",list(map(len,opts)),"slots",slots,flush=True)

# Compile the singleton forced-blue matrix and propagate all four-edge
# clockwise blue paths, iterating to closure. Bit q in a uint32 row
# denotes the vertex q of the 29-vertex physical singleton order.
def close(p,s):
    seq=list(range(28)); seq.insert(p,28); zi=seq.index(cz); n=29
    red=np.zeros((n,n,N),bool); blue=np.zeros_like(red)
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
    valid=np.ones(N,bool)
    loc=[q for q in range(28) if q!=cz and (((q<p)^((q<cz)!=(p<=cz)))==(s==0))]
    for h in range(3): valid &= (W[loc]==h).any(0) if loc else False
    # Bit-parallelize over words, not vertices.
    nb=(N+63)//64
    def pack(a):
        return np.packbits(np.pad(a,((0,0),(0,0),(0,64*nb-N))),axis=2,bitorder="little").view(np.uint64)
    def unpack(a):
        return np.unpackbits(a.view(np.uint8),axis=2,bitorder="little")[:,:,:N].astype(bool)
    for it in range(20):
        L=np.ones((n,n,N),np.uint8); H=L.copy(); col=np.ones((n,N),np.uint8)
        for i in reversed(range(n-1)):
            row=np.ones(N,np.uint8)
            for j in range(i+1,n):
                L[i,j]=col[j]; H[i,j]=row
                np.maximum(row,(1+L[i,j])*red[i,j],out=row)
                np.maximum(col[j],(1+H[i,j])*red[i,j],out=col[j])
        col.fill(1)
        for i in range(n-1):
            row=np.ones(N,np.uint8)
            for j in reversed(range(i+1,n)):
                forced=(row+L[i,j]>=10)|(col[j]+H[i,j]>=10)
                valid &= ~(forced&red[i,j]); blue[i,j]|=forced
                a=(1+col[j])*red[i,j]; b=(1+row)*red[i,j]
                np.maximum(row,a,out=row); np.maximum(col[j],b,out=col[j])
        B=pack(blue|blue.transpose(1,0,2)); T=np.zeros_like(B); U=np.zeros_like(B)
        for i in range(n):
            for d in range(2,n):
                j=(i+d)%n; x=(i+np.arange(1,d))%n
                T[i,j]=np.bitwise_or.reduce(B[i,x]&B[x,j],axis=0)
        for i in range(n):
            for d in range(4,n):
                j=(i+d)%n; x=(i+np.arange(2,d-1))%n
                U[i,j]=np.bitwise_or.reduce(T[i,x]&T[x,j],axis=0)
        req=unpack(U|U.transpose(1,0,2))
        req=np.triu(np.ones((n,n),bool),1)[:,:,None]&req
        valid &= ~(req&blue).any(axis=(0,1))
        if not ((req&~red)&valid).any(): break
        red |= req
    pos={q:i for i,q in enumerate(seq)}
    def val(i,j):
        a,b=sorted((pos[i],pos[j]))
        return blue[a,b].astype(np.int8)-red[a,b].astype(np.int8)
    return valid,[val(q,28) for q in range(28)],{ij:val(*ij) for ij in combinations(range(28),2)}
one={t:close(*t) for t in slots}
print("singleton survivors",sum(int(x[0].sum()) for x in one.values()),"elapsed",round(monotonic()-start,1),flush=True)

def build(k,js):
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
        f={x:var() for x in ks}; add(*f.values())
        for a,b in combinations(f.values(),2): add(-a,-b)
        return f
    A,B=[list(flags(range(len(x))).values()) for x in opts]
    @lru_cache(None)
    def rect(raw):
        ar=np.frombuffer(raw,np.uint8).reshape(len(A),len(B))
        bins=defaultdict(list)
        for j,row in enumerate(ar):
            if row.any(): bins[row.tobytes()].append(j)
        return Or(And(1 if len(js)==len(A) else Or(A[j] for j in js),
                      1 if all(bs) else Or(B[j] for j,v in enumerate(bs) if v))
                  for bs,js in bins.items())
    def member(arr): return rect(arr.astype(np.uint8,copy=False).tobytes())
    dom=[flags(t for t in slots if (t[0]<=mid)==(a<k) and
               any((t[0]<=cz)==(a<j-cz) for j in js)) for a in range(12)]
    for i in range(11):
        for (p,s),u in dom[i].items():
            for (q,t),v in dom[i+1].items():
                if p>q: add(-u,-v)
    pre=[1]+[Or(v for (p,s),v in ds.items() if p<=cz) for ds in dom]+[-1]
    zvar={z:And(pre[z-cz],-pre[z-cz+1]) for z in js}
    add(*zvar.values())
    lt={}
    for i,j in combinations(range(40),2):
        if j<28 or i>=28: v=1
        else: v=Or(q for (p,s),q in dom[j-28].items() if i<p)
        lt[i,j]=v; lt[j,i]=-v
    E={}
    used={t:Or(ds[t] for ds in dom if t in ds) for t in slots}
    for i,j in combinations(range(40),2):
        if j<28:
            if cz in (i,j): e=1
            else:
                u,v=(j,i) if i<cz<j else (i,j)
                red=W[u]>=W[v]
                if red.all(): e=-1
                else:
                    e=var(); add(-member(red),-e)
                    for color in (-1,1):
                        req=np.logical_and.reduce([~one[t][0] | (one[t][2][i,j]==color) for t in slots])
                        add(-member(req),color*e)
                        for t in slots:
                            if used[t]!=-1:
                                add(-used[t],-member((one[t][2][i,j]==color)&~req),color*e)
        elif i==cz: e=-1
        else: e=var()
        E[i,j]=E[j,i]=e
    for x,ds in enumerate(dom,28):
        for t,u in ds.items():
            valid,ex,ec=one[t]; add(-u,member(valid))
            for j in range(28):
                for v in (-1,1): add(-u,-member(ex[j]==v),v*E[x,j])

    # Exact inward red paths on two interleaved chains. For previous endpoint
    # i and new endpoint j, query for a continuation beyond i in each chain.
    # Cache range ORs on a chain; they are independent of every gap choice.
    D={}
    for (i,j),e in E.items():
        D[i,j]=[And(-e,lt[j,i]),And(-e,lt[i,j])]
    for t in range(3,11):
        T={}
        for j in range(40):
            for d in (0,1):
                # If i<j, the next k is >i and <j; D[j,k][0] supplies k<j.
                v=[D[j,q][1-d] if q!=j else -1 for q in range(40)]
                prefix=[-1]*29; suffix=[-1]*29
                for q in range(28): prefix[q+1]=Or((prefix[q],v[q]))
                for q in reversed(range(28)): suffix[q]=Or((suffix[q+1],v[q]))
                for i in range(40):
                    if i==j: continue
                    e=E[i,j]; o=lt[i,j] if d else lt[j,i]
                    if e==1 or o==-1: f=-1
                    else:
                        if i<28:
                            within=suffix[i+1] if d else prefix[i]
                            cross=Or(And(v[q],lt[i,q] if d else lt[q,i]) for q in range(28,40))
                        else:
                            within=Or(v[i+1:40] if d else v[28:i])
                            cross=Or(And(ev,suffix[p] if d else prefix[p]) for (p,s),ev in dom[i-28].items())
                        ext=Or((within,cross))
                        if t==10: add(e,-o,-ext); f=-1
                        else: f=And(-e,o,ext)
                    if (i,j) not in T: T[i,j]=[-1,-1]
                    T[i,j][d]=f
        D=T

    # For these slots all L precede all E in anchor order. On any canonical
    # blue perimeter with both core and outsiders, the closing core contacts
    # put its chosen core interval after its last L and before its first E.
    # If only E (or only L) are present the corresponding one-sided inequality
    # suffices. Thus canonical perimeters are necessary exclusions for all z.
    canon=list(range(cz+1,28))+list(range(cz))+list(range(28+k,40))+list(range(28,28+k))
    assert len(set(canon))==39
    two={}
    for i in range(39):
        for dist in range(1,39):
            j=(i+dist)%39
            paths={(E[canon[i],canon[q]],E[canon[q],canon[j]])
                   for u in range(1,dist) for q in [(i+u)%39]}
            paths={t for t in paths if -1 not in t}
            f=1 if (1,1) in paths else var() if paths else -1; two[i,j]=f
            for a,b in paths: add(-a,-b,f)
    for i,h,j in combinations(range(39),3):
        for a,b,d in ((i,h,j),(h,j,i),(j,i,h)):
            add(-E[canon[d],canon[a]],-two[a,b],-two[b,d])
    def cap(xs,k,enc):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv); F.extend(f.clauses)
    for i in range(40):
        xs=[E[i,j] for j in range(40) if j!=i]
        cap(xs,27,EncType.seqcounter)
        # Any degree-27 vertex with >=2 blue neighbors on each side has
        # projected cut 2..25, already completely excluded in turns 5--13.
        # Both endpoints of the implication are in *physical* linear order.
        others=[j for j in range(40) if j!=i]
        def two_or(vs):
            seen=-1; any2=-1
            for x in vs:
                any2=Or((any2,And(x,seen))); seen=Or((seen,x))
            return any2
        before=two_or([And(E[i,j],lt[j,i]) for j in others])
        after=two_or([And(E[i,j],lt[i,j]) for j in others])
        cap(xs+[And(before,after)],27,EncType.seqcounter)
    cap([-E[i,j] for i,j in combinations(range(40),2)],284,EncType.cardnetwrk)
    return F,E,lt,zvar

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

done=set(); attempted=set(); timeouts=[]; found=False
for k in (4,3,2,1,0):
    if monotonic()-start>250: break
    F,E,lt,Z=build(k,anchors[k])
    with Solver(name='cadical195',bootstrap_with=F) as s:
        for j in sorted(Z,key=lambda x:-abs(x-32)):
            if monotonic()-start>253: break
            attempted.add((j,k)); end=min(start+259,monotonic()+15)
            ans=None
            while ans is None and monotonic()<end:
                s.conf_budget(3000); ans=s.solve_limited(assumptions=[Z[j]])
            if ans:
                model=set(s.get_model())
                seq=sorted(range(40),key=lambda i:sum(lt[h,i] in model for h in range(40) if h!=i))
                assert all(lt[u,v] in model for u,v in combinations(seq,2))
                m=[sum(1<<j for j,y in enumerate(seq) if x!=y and E[x,y] in model) for x in seq]
                ct=verify(m); print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
                assert ct==(0,0,0); found=True; break
            elif ans is False: done.add((j,k)); s.add_clause([-Z[j]])
            else: timeouts.append((j,k))
            print("cut 1",j,k,"status",ans,"conflicts",s.accum_stats()['conflicts'],
                  "clauses",len(F),"elapsed",round(monotonic()-start,1),flush=True)
    if found: break
allcases={(j,k) for k,js in anchors.items() for j in js}
new=2116 if allcases==done else 0
print("exhausted",sorted(done),"timeouts",timeouts,"unattempted",sorted(allcases-attempted),
      "cumulative word-cuts exhausted",18888+new,"remaining",6348-new)
```
