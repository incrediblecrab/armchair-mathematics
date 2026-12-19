```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
masks={0:168110929840439978,1:186142920535966376}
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
groups=defaultdict(list)
def join(s,a,b,d):
    if len(s)==28:
        c=s.index(3)
        w=s[:c]+s[c+1:]
        if ok(w,c): groups[c].append(w[c:]+b'\3'+w[:c])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
    if len(s)<=1 and 3 not in s and 3 in A and 3 in B and 3 in D:
        join(s+b'\3',A[3],B[3],D[3])
join(b'',0,0,0)
assert [len(groups[c]) for c in (0,1)]==[2116,1058]

@lru_cache(None)
def prepare(c):
    cz=27-c; mid=13-c
    opts=[sorted({bytes(v for v in w if v in (h,h+1,3)) for w in groups[c]}) for h in (0,1)]
    idx={tuple(bytes(v for v in w if v in (h,h+1,3)) for h in (0,1)):w for w in groups[c]}
    words=[idx[a,b] for a in opts[0] for b in opts[1]]
    W=np.array([list(w) for w in words],np.int8).T; N=len(words)
    slots=[(p,s) for p in range(29) for s in (0,1) if masks[c]>>(2*p+s)&1]
    assert all((s==1)==(p<=mid or p>cz) for p,s in slots)
    assert max((c+p)%28 for p,s in slots if s)<min((c+p)%28 for p,s in slots if not s)
    one={}
    for p,s in slots:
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
        for it in range(12):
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
            B=np.packbits(blue|blue.transpose(1,0,2),axis=2,bitorder="little")
            T=np.zeros_like(B); U=np.zeros_like(B)
            for i in range(n):
                for d in range(2,n):
                    j=(i+d)%n; x=(i+np.arange(1,d))%n
                    T[i,j]=np.bitwise_or.reduce(B[i,x]&B[x,j],axis=0)
            for i in range(n):
                for d in range(4,n):
                    j=(i+d)%n; x=(i+np.arange(2,d-1))%n
                    U[i,j]=np.bitwise_or.reduce(T[i,x]&T[x,j],axis=0)
            req=np.unpackbits(U|U.transpose(1,0,2),axis=2,bitorder="little")[:,:,:N].astype(bool)
            req &= np.triu(np.ones((n,n),bool),1)[:,:,None]
            valid &= ~(req&blue).any(axis=(0,1))
            if not ((req&~red)&valid).any(): break
            red |= req
        def value(u,v):
            i,j=sorted((seq.index(u),seq.index(v)))
            return blue[i,j].astype(np.int8)-red[i,j].astype(np.int8)
        one[p,s]=valid,[value(q,28) for q in range(28)],{ij:value(*ij) for ij in combinations(range(28),2)}
    print("prepared cut",c,"slots",slots,"singletons",sum(int(x[0].sum()) for x in one.values()),flush=True)
    return opts,W,slots,one

def build(c,k,js):
    cz=27-c; mid=13-c; opts,W,slots,one=prepare(c)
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
    def cap(xs,k,enc=EncType.seqcounter):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv); F.extend(f.clauses)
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
    Z={z:And(pre[z-cz],-pre[z-cz+1]) for z in js}
    add(*Z.values())
    E={}; used={t:Or(ds[t] for ds in dom if t in ds) for t in slots}
    def edge(i,j): return E[min(i,j),max(i,j)]
    for i,j in combinations(range(40),2):
        if j<28 and cz in (i,j): e=1
        elif i==cz: e=-1
        elif j>=28: e=var()
        else:
            u,v=(j,i) if i<cz<j else (i,j)
            red=W[u]>=W[v]
            if red.all(): e=-1
            else:
                e=var(); add(-member(red),-e)
                for color in (-1,1):
                    req=np.logical_and.reduce([~one[t][0] | (one[t][2][i,j]==color) for t in used if used[t]!=-1])
                    add(-member(req),color*e)
                    for t in slots:
                        if used[t]!=-1: add(-used[t],-member((one[t][2][i,j]==color)&~req),color*e)
        E[i,j]=e
    for x,ds in enumerate(dom,28):
        for t,u in ds.items():
            valid,ex,ec=one[t]; add(-u,member(valid))
            for j in range(28):
                for v in (-1,1): add(-u,-member(ex[j]==v),v*edge(x,j))

    # Order-correct fixed-identity C5 relaxation. Insert z at the end:
    # in this order any C5 via z would be a forward blue four-path in
    # its contiguous core, which the three increasing levels forbid.
    canon=list(range(cz+1,28))+list(range(cz))+list(range(28+k,40))+list(range(28,28+k))+[cz]
    assert sorted(canon)==list(range(40))
    two={}
    for i in range(40):
        for dist in range(1,40):
            j=(i+dist)%40
            # Equivalence here, not only implication: a false-positive
            # reachability flag must not disguise a triangle-free edge.
            two[i,j]=Or(And(edge(canon[i],canon[q]),edge(canon[q],canon[j]))
                        for u in range(1,dist) for q in [(i+u)%40])
    for i,h,j in combinations(range(40),3):
        for a,b,d in ((i,h,j),(h,j,i),(j,i,h)):
            add(-edge(canon[d],canon[a]),-two[a,b],-two[b,d])
    # At anchor i the first-only, last-only (each allowing isolated),
    # and mixed sets have total size d_i + isolated_i + mixed_nonneighbors_i.
    # Each is a red clique, even in the canonical order (clique avoidance
    # does not depend on order). Globally there are <=44 exceptional pairs.
    extra={}
    for i,j in combinations(range(40),2):
        e=edge(canon[i],canon[j]); a,b=two[i,j],two[j,i]
        extra[i,j]=Or((And(e,-a,-b),And(-e,a,b)))
    cap(list(extra.values()),44,EncType.cardnetwrk)
    for i in range(40):
        js0=[j for j in range(40) if j!=i]
        de=[edge(canon[i],canon[j]) for j in js0]
        ex=[extra[min(i,j),max(i,j)] for j in js0]
        cap(de+ex,27,EncType.cardnetwrk)
        for t in ([And(e,-two[i,j]) for e,j in zip(de,js0)],
                  [And(e,-two[j,i]) for e,j in zip(de,js0)],
                  [And(two[i,j],two[j,i]) for j in js0]):
            cap(t,9)
    cap([-e for e in E.values()],284,EncType.cardnetwrk)

    pos=[{} for _ in range(40)]
    for a,ds in enumerate(dom):
        for (p,s),v in ds.items(): pos[p+a][28+a]=v
    for p in range(28):
        le=[1]+[Or(v for (q,s),v in ds.items() if q<=p) for ds in dom]+[-1]
        for a in range(13):
            v=And(le[a],-le[a+1])
            if v!=-1: pos[p+a][p]=v
    for ps in pos:
        add(*ps.values())
        for a,b in combinations(ps.values(),2): add(-a,-b)
    red={}
    for i,j in combinations(range(40),2):
        terms=[(a,b,edge(u,v)) for u,a in pos[i].items() for v,b in pos[j].items() if u!=v]
        vals={e for a,b,e in terms}
        if len(vals)==1: f=-next(iter(vals))
        else:
            f=var()
            for a,b,e in terms: add(-a,-b,e,f); add(-a,-b,-e,-f)
        red[i,j]=f
    def extend(carry,r,prev):
        if carry==1 or r==prev==1: return 1
        if -1 in (r,prev) or r==-prev: return carry
        if carry==-1 and r==1: return prev
        if carry==-1 and prev==1: return r
        v=var(); add(-carry,v); add(-r,-prev,v)
        return v
    L,H,Ao,Bo={},{},{},{}
    for width in range(1,40):
        for i in range(40-width):
            j=i+width; r=red[i,j]
            for t in range(2,min(7,width+1)+1):
                L[t,i,j]=extend(L.get((t,i,j-1),-1),r,1 if t==2 else H.get((t-1,i+1,j),-1))
                H[t,i,j]=extend(H.get((t,i+1,j),-1),r,1 if t==2 else L.get((t-1,i,j-1),-1))
    for i in range(39):
        for j in reversed(range(i+1,40)):
            r=red[i,j]
            for t in range(2,8):
                Ao[t,i,j]=extend(Ao.get((t,i,j+1),-1),r,1 if t==2 else Bo.get((t-1,i-1,j),-1))
                Bo[t,i,j]=extend(Bo.get((t,i-1,j),-1),r,1 if t==2 else Ao.get((t-1,i,j+1),-1))
            for t in range(3,8):
                add(-r,-Ao.get((t,i,j+1),-1),-H.get((10-t,i+1,j),-1))
                add(-r,-Bo.get((t,i-1,j),-1),-L.get((10-t,i,j-1),-1))
    # Conditional degree bound for all physical positions. No circular use:
    # only already exhausted projected cuts 2 through 25 are invoked.
    def two_or(vs):
        seen=-1; any2=-1
        for x in vs: any2=Or((any2,And(x,seen))); seen=Or((seen,x))
        return any2
    for i in range(40):
        bef=[-red[j,i] for j in range(i)]; aft=[-red[i,j] for j in range(i+1,40)]
        cap(bef+aft+[And(two_or(bef),two_or(aft))],27)
    return F,E,pos,Z

def verify(m):
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(red(k,j,t-1,1) for k in range(i+1,j))
        return sum(red(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    per=[(a,b,c,d,e) for a,b,c,d,e in combinations(range(40),5)
         if blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a)]
    return I,R,per

done=[]; limited=[]; found=False
jobs=[(1,0,list(range(34,39)))]+[(0,k,[z for z in range(29,40) if k<=z-27 and (z,k)!=(39,0)])
                                   for k in reversed(range(13))]
for c,k,js in jobs:
    if monotonic()-start>250: break
    F,E,pos,Z=build(c,k,js)
    with Solver(name='cadical195',bootstrap_with=F) as s:
        for j in sorted(js,reverse=True):
            if monotonic()-start>254: break
            end=min(start+260,monotonic()+(38 if c else 8))
            ans=None
            while ans is None and monotonic()<end:
                s.conf_budget(3000); ans=s.solve_limited(assumptions=[Z[j]])
                if ans:
                    model=set(s.get_model())
                    seq=[next(u for u,t in ps.items() if t in model) for ps in pos]
                    assert sorted(seq)==list(range(40))
                    m=[sum(1<<l for l,v in enumerate(seq) if u!=v and E[min(u,v),max(u,v)] in model)
                       for u in seq]
                    I,R,per=verify(m); assert I==R==0
                    if not per:
                        print("BLUE masks",m,"independent (I,R,C)",(I,R,0),flush=True); found=True; break
                    for q in per:
                        cuts=[-pos[h][seq[h]] for h in q]
                        for h,l in zip(q,q[1:]+q[:1]):
                            u,v=sorted((seq[h],seq[l])); cuts.append(-E[u,v])
                        s.add_clause(list(set(cuts)-{-1}))
                    ans=None
            if ans is False: done.append((c,j,k)); s.add_clause([-Z[j]])
            if ans is None: limited.append((c,j,k))
            print("canonical deficit",c,j,k,"status",ans,"conflicts",s.accum_stats()['conflicts'],
                  "elapsed",round(monotonic()-start,1),flush=True)
            if found: break
    if found: break
new=2116 if all((1,j,0) in done for j in range(34,39)) else 0
if all((0,j,k) in done for c,k,js in jobs if c==0 for j in js): new+=4232
print("exhausted splits",done,"timed out",limited,"new fully exhausted word-cuts",new,
      "cumulative",18888+new,"remaining",6348-new)
```
