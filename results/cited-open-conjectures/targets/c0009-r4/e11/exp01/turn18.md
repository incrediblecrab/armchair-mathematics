```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
left = {
 (38,0):[0,1,2,3,6,7], (37,0):[0,1,2,3,4,5,6,7,9,10,15,16,17,18,19,23],
 (36,0):[0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20],
 (35,0):[0,1,2,3,4,6,7,8,10,11,12,15,16,17],
 (34,0):[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,19,20,21],
 (37,1):[3,4,7,8,10,11,12,17], (36,1):[2,3,4,6,7,8,10,11,12,13,16,17,19,20,21,25],
 (35,1):[2,3,4,6,7,8,10], (37,2):[4,8], (36,2):[0,2,3,4,7,8,10,11,17],
 (35,2):[0,1,2,3,4,5,6,7,8,10,11,16], (34,2):[0,1,2,3,4,5,6,7,8],
 (36,5):[3], (34,6):[0,1,2,3]}
jobs=defaultdict(set)
for (z,a),bb in left.items():
    for b in bb: jobs[a,b].add(z)
keys=sorted(jobs)
assert len(keys)==57

def ok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c; col=[1]*n
    for i in reversed(range(n-1)):
        row=1
        for j in range(i+1,n):
            if (v[i]<=v[j] if i<split<=j else v[i]>=v[j]):
                a,b=1+col[j],1+row
                if max(a,b)>=10:return False
                row,col[j]=max(row,a),max(col[j],b)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(v<2*i+1 for i,v in enumerate(ones)):continue
    w=bytes(int(j in ones) for j in range(18))
    for k in range(19):
        if not ok(w,k):continue
        u=0
        for a in w[:k]+b'\3'+w[k:]:
            if a not in tr[u]:tr[u][a]=len(tr);tr.append({})
            u=tr[u][a]
words=[]
def join(s,a,b,d):
    if len(s)==28:
        w=s[:1]+s[2:]
        if ok(w,1):words.append(w[1:]+b'\3'+w[:1])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if len(s)==1:
        if 3 in A and 3 in B and 3 in D:join(s+b'\3',A[3],B[3],D[3])
        return
    if 0 in A and 0 in B:join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D:join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D:join(s+b'\2',a,B[1],D[1])
join(b'',0,0,0)
def sig(w):return tuple(bytes(a for a in w if a in (h,h+1,3)) for h in (0,1))
tab={sig(w):w for w in words}
opts=[sorted({q[h] for q in tab}) for h in (0,1)]
assert len(tab)==1058 and list(map(len,opts))==[23,46]
ww=[tab[opts[0][a],opts[1][b]] for a,b in keys]
W=np.array(list(map(list,ww)),np.int8).T
N=len(ww); gaps=range(22,29); cz=26

# For each pair of gap choices, propagate on the INDUCED 30-vertex
# graph. Record forced colors in a fixed identity basis. A conflict
# forbids that pair, even if ten more outsiders could be inserted.
def closure(ps):
    ids=list(range(28))
    for a,p in reversed(list(enumerate(ps))):ids.insert(p,28+a)
    n=len(ids); zi=ids.index(cz)
    R=np.zeros((n,n,N),bool); B=np.zeros_like(R)
    for i,j in combinations(range(n),2):
        u,v=ids[i],ids[j]
        if cz in (u,v):
            if max(u,v)>=28:R[i,j]=True
            else:B[i,j]=True
            continue
        if i<zi<j:u,v=v,u
        if u<28 and v<28:R[i,j]=W[u]>=W[v]
        elif u<28:R[i,j]=ps[v-28]>cz
        elif v<28:R[i,j]=ps[u-28]<=cz
        else:R[i,j]=(ps[u-28]<=cz<ps[v-28])
    good=np.ones(N,bool)
    while True:
        L=np.ones((n,n,N),np.uint8); H=L.copy(); col=np.ones((n,N),np.uint8)
        for i in reversed(range(n-1)):
            row=np.ones(N,np.uint8)
            for j in range(i+1,n):
                L[i,j]=col[j];H[i,j]=row
                np.maximum(row,(1+L[i,j])*R[i,j],out=row)
                np.maximum(col[j],(1+H[i,j])*R[i,j],out=col[j])
        col.fill(1)
        for i in range(n-1):
            row=np.ones(N,np.uint8)
            for j in reversed(range(i+1,n)):
                B[i,j]|=(row+L[i,j]>=10)|(col[j]+H[i,j]>=10)
                a=(1+col[j])*R[i,j];b=(1+row)*R[i,j]
                np.maximum(row,a,out=row);np.maximum(col[j],b,out=col[j])
        bits=np.packbits(B|B.transpose(1,0,2),axis=2,bitorder="little")
        T=np.zeros_like(bits); U=np.zeros_like(T)
        for i in range(n):
            for d in range(2,n):
                j=(i+d)%n; x=(i+np.arange(1,d))%n
                T[i,j]=np.bitwise_or.reduce(bits[i,x]&bits[x,j],axis=0)
        for i in range(n):
            for d in range(4,n):
                j=(i+d)%n;x=(i+np.arange(2,d-1))%n
                U[i,j]=np.bitwise_or.reduce(T[i,x]&T[x,j],axis=0)
        req=np.unpackbits(U|U.transpose(1,0,2),axis=2,bitorder="little")[:,:,:N].astype(bool)
        req&=np.triu(np.ones((n,n),bool),1)[:,:,None]
        good&=~((R|req)&B).any(axis=(0,1))
        if not ((req&~R)&good).any():break
        R|=req
    M=B.astype(np.int8)-(R|req).astype(np.int8)
    M+=M.transpose(1,0,2).copy()
    ix=np.argsort(ids)
    return good,M[ix][:,ix,:].transpose(2,0,1).copy()
pre={ps:closure(ps) for size in (1,2) for ps in combinations_with_replacement(gaps,size)}
print("compiled word/gap-pair contexts",28*N,"conflicting",
      sum(N-int(v[0].sum()) for ps,v in pre.items() if len(ps)==2),flush=True)

def build(wi,zs):
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1;return nv
    def add(*xs):
        if 1 not in xs:F.append([x for x in xs if x!=-1])
    @lru_cache(None)
    def oc(a):
        if not a:return -1
        if 1 in a or any(-x in a for x in a):return 1
        if len(a)==1:return next(iter(a))
        v=var();add(-v,*a)
        for x in a:add(-x,v)
        return v
    def Or(xs):return oc(frozenset(xs)-{-1})
    def And(*xs):return -Or(-x for x in xs)
    def flags(ks):
        ks=list(ks)
        if len(ks)==1:return {ks[0]:1}
        d={k:var() for k in ks};add(*d.values())
        for a,b in combinations(d.values(),2):add(-a,-b)
        return d
    dom=[flags(p for p in gaps if any((p<=cz)==(a<z-cz) for z in zs)) for a in range(12)]
    for i in range(11):
        for p,a in dom[i].items():
            for q,b in dom[i+1].items():
                if p>q:add(-a,-b)
    preZ=[1]+[Or(v for p,v in ds.items() if p<=cz) for ds in dom]+[-1]
    Z={z:And(preZ[z-cz],-preZ[z-cz+1]) for z in zs};add(*Z.values())
    used={p:Or(ds[p] for ds in dom if p in ds) for p in gaps}
    S={p:pre[p,][1][wi] for p in gaps}
    E={}
    def edge(i,j):return E[min(i,j),max(i,j)]
    for i,j in combinations(range(40),2):
        if j<28: choices=[(used[p],S[p][i,j]) for p in gaps if used[p]!=-1]
        elif i<28:choices=[(v,S[p][i,28]) for p,v in dom[j-28].items()]
        else:choices=[]
        vs={v for _,v in choices}
        e=1 if vs=={1} else -1 if vs=={-1} else var();E[i,j]=e
        if abs(e)>1:
            for v,s in choices:
                if s:add(-v,int(s)*e)

    # In a pair context, transmit only consequences not present in the
    # corresponding singleton(s). Shared core-core consequences need one
    # occupancy guard per gap-pair, not one guard per outsider-pair.
    corepairs=list(combinations(range(28),2))
    for p,q in combinations_with_replacement(gaps,2):
        mat=pre[p,q][1][wi]
        guards=[]; good=pre[p,q][0][wi]
        delta=[[(i,int(mat[i,28+h])) for i in range(28)
                if mat[i,28+h] and mat[i,28+h]!=S[(p,q)[h]][i,28]] for h in (0,1)]
        for x,y in combinations(range(12),2):
            if p not in dom[x] or q not in dom[y]:continue
            u,v=dom[x][p],dom[y][q]
            if not good:add(-u,-v);continue
            f=And(u,v);guards.append(f)
            if mat[28,29]:add(-f,int(mat[28,29])*edge(28+x,28+y))
            for h,t in enumerate((28+x,28+y)):
                for i,s in delta[h]:add(-f,s*edge(i,t))
        if guards:
            f=Or(guards)
            for i,j in corepairs:
                s=mat[i,j]
                if s and s!=S[p][i,j] and s!=S[q][i,j]:add(-f,int(s)*edge(i,j))

    # Additional short clauses: all ten-subsets of K9 + x + y. With
    # the word fixed the rank of each outsider depends only on its gap.
    P=(0,9,1,8,2,7,3,6,4,5)
    @lru_cache(None)
    def pats(r,s):
        sq=list(range(9));sq.insert(s,10);sq.insert(r,9); pats=set()
        for sub in combinations(sq,10):
            for walk in (P,tuple(9-i for i in P)):
                pats.add(frozenset(tuple(sorted((sub[a],sub[b]))) for a,b in zip(walk,walk[1:])
                                   if max(sub[a],sub[b])>=9))
        return [v for v in pats if not any(w<v for w in pats)]
    cl=[[i for i,h in enumerate(ww[wi]) if h==t] for t in range(3)]
    for K in cl:
        ranks=[{r:Or(v for p,v in ds.items() if sum(i<p for i in K)==r)
                for r in {sum(i<p for i in K) for p in ds}} for ds in dom]
        for x,y in combinations(range(12),2):
            ids=K+[28+x,28+y]
            for r,u in ranks[x].items():
                for s,v in ranks[y].items():
                    if r<=s:
                        for pat in pats(r,s):add(-u,-v,*(edge(ids[i],ids[j]) for i,j in pat))

    pos=[{} for _ in range(40)]
    for a,ds in enumerate(dom):
        for p,v in ds.items():pos[p+a][28+a]=v
    for p in range(28):
        pref=[1]+[Or(v for q,v in ds.items() if q<=p) for ds in dom]+[-1]
        for a in range(13):
            v=And(pref[a],-pref[a+1])
            if v!=-1:pos[p+a][p]=v
    for ps in pos:
        add(*ps.values())
        for u,v in combinations(ps.values(),2):add(-u,-v)
    red={}
    for i,j in combinations(range(40),2):
        tt=[(p,q,edge(u,v)) for u,p in pos[i].items() for v,q in pos[j].items()
            if u!=v and not ((u<28)==(v<28) and u>v)]
        vals={e for p,q,e in tt}
        f=-next(iter(vals)) if len(vals)==1 else var();red[i,j]=f
        if len(vals)>1:
            for p,q,e in tt:add(-p,-q,e,f);add(-p,-q,-e,-f)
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
            j=i+w
            for t in range(2,min(10,w+1)+1):
                L[t,i,j]=ext(L.get((t,i,j-1),-1),red[i,j],1 if t==2 else H[t-1,i+1,j],t==10)
                H[t,i,j]=ext(H.get((t,i+1,j),-1),red[i,j],1 if t==2 else L[t-1,i,j-1],t==10)

    # The physical blue-cycle constraints alone suffice. Also use the
    # compact order-independent clauses obtained by swapping adjacent
    # red pairs: the three clique blocks followed by the outsider chain.
    def blue(i,j):return -red[min(i,j),max(i,j)]
    two={}
    for i,j in combinations(range(40),2):
        ps={(blue(i,q),blue(q,j)) for q in range(i+1,j)}
        ps={ab for ab in ps if -1 not in ab}
        v=1 if (1,1) in ps else var() if ps else -1;two[i,j]=v
        for a,b in ps:add(-a,-b,v)
    for i,q,j in combinations(range(40),3):add(-blue(i,j),-two[i,q],-two[q,j])
    O=range(28,40)
    path2={(x,y):Or(And(edge(x,t),edge(t,y)) for t in range(x+1,y)) for x,y in combinations(O,2)}
    for x,y in combinations(O,2):
        p3=Or(And(path2[x,t],edge(t,y)) for t in range(x+2,y))
        for K in cl:
            for a in K:add(-p3,-edge(a,x),-edge(a,y))
    for h in cl[1]:
        a={y:Or(And(edge(y,t),edge(t,h)) for t in cl[0]) for y in O}
        b={x:Or(And(edge(h,t),edge(t,x)) for t in cl[2]) for x in O}
        for x,y in combinations(O,2):add(-edge(x,y),-a[y],-b[x])
    for h,d in combinations(range(3),2):
        for b in cl[d]:
            first={y:Or(And(edge(y,a),edge(a,b)) for a in cl[h]) for y in O}
            for x,y in combinations(O,2):add(-path2[x,y],-first[y],-edge(b,x))
    def cap(xs,k,enc):
        nonlocal nv
        k-=xs.count(1);xs=[x for x in xs if abs(x)>1]
        if k<0:F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv);F.extend(f.clauses)
    for i in range(40):cap([blue(i,j) for j in range(40) if j!=i],27,EncType.seqcounter)
    cap([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E,pos,Z

def verify(m):
    def blue(i,j):return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j):return 0
        if t==2:return 1
        if d==0:return sum(red(q,j,t-1,1) for q in range(i+1,j))
        return sum(red(i,q,t-1,0) for q in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    return I,R,C

unseen=set(keys); timed={}; found=False
for wi in sorted(range(N),key=lambda i:(len(jobs[keys[i]]),keys[i])):
    if monotonic()-start>252:break
    key=keys[wi];zs=sorted(jobs[key])
    F,E,pos,Z=build(wi,zs);unseen.remove(key)
    with Solver(name='cadical195',bootstrap_with=F) as s:
        s.conf_budget(18000);ans=s.solve_limited()
        if ans is None:
            still=[]
            for z in zs:
                if monotonic()-start>257:still.append(z);continue
                s.conf_budget(32000);av=s.solve_limited(assumptions=[Z[z]])
                if av is True:ans=True;break
                if av is False:s.add_clause([-Z[z]])
                else:still.append(z)
            if ans is not True:
                if still:timed[key]=still
                else:ans=False
        if ans:
            model=set(s.get_model())
            seq=[next(u for u,t in ps.items() if t in model) for ps in pos]
            assert sorted(seq)==list(range(40))
            m=[sum(1<<j for j,y in enumerate(seq) if x!=y and E[min(x,y),max(x,y)] in model) for x in seq]
            ct=verify(m);print("BLUE neighbor masks",m,"independent (I,R,C)",ct,flush=True)
            assert ct==(0,0,0);found=True
        if ans is None or len(unseen)%8==0 or found:
            print("cut 1 A,B",key,"status",ans,"outstanding anchors",timed.get(key,[]),
                  "unattempted words",len(unseen),"elapsed",round(monotonic()-start,1),flush=True)
    if found:break
print("cut 1 timed-out words/anchors",sorted(timed.items()),"unattempted words",sorted(unseen))
nopen=len(unseen)+len(timed)
print("exhausted whole word-cuts including reflections",25236-4232-2*nopen,
      "remaining cut 0/27",4232,"remaining cut 1/26",2*nopen)
```
