```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
def coreok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c
    col=[1]*n
    for i in range(n-2,-1,-1):
        row=1
        for j in range(i+1,n):
            if (v[i]<=v[j] if i<split<=j else v[i]>=v[j]):
                a,b=1+col[j],1+row
                if a>=10 or b>=10: return False
                row,col[j]=max(row,a),max(col[j],b)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(t<2*i+1 for i,t in enumerate(ones)): continue
    w=bytes(int(j in ones) for j in range(18))
    for c in range(19):
        if not coreok(w,c): continue
        node=0
        for a in w[:c]+b'\3'+w[c:]:
            if a not in tr[node]:
                tr[node][a]=len(tr); tr.append({})
            node=tr[node][a]
cores=[]
def join(s,a,b,d):
    if len(s)==28:
        c=s.index(3)
        w=s[:c]+s[c+1:]
        if c<=13 and coreok(w,c): cores.append((w,c))
        return
    A,B,D=tr[a],tr[b],tr[d]
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
    if 3 in A and 3 in B and 3 in D: join(s+b'\3',A[3],B[3],D[3])
join(b'',0,0,0)
assert len(cores)==12618
W=np.array([list(w) for w,c in cores],np.int8)
C=np.array([c for w,c in cores],np.int8)
masks=np.zeros(len(C),np.uint64)
def status(a,b):
    if a==3 or b==3: return 1 if (b if a==3 else a)%8<3 else -1
    if a>=8>b: a,b=b,a
    a,b=a%8,b%8
    if a<3 and b<3: return -int(a>=b)
    return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))
S=np.array([[status(a,b) for b in range(16)] for a in range(16)],np.int8)
for lo in range(0,len(C),96):
    ids=np.arange(lo,min(lo+96,len(C)))
    q=np.arange(58)[None,:]; gap=(C[ids,None]+q//2)%28
    valid=np.ones(gap.shape,bool)
    for h in range(3):
        first=(W[ids]==h).argmax(1)[:,None]+1
        last=27-(W[ids,::-1]==h).argmax(1)[:,None]
        valid &= np.where(q%2==0,gap>=first,gap<last)
    i,t=np.nonzero(valid); ii=ids[i]; p=t//2
    j=np.arange(29)[None,:]; corej=j-(j>p[:,None])
    z=27-C[ii,None]; cj=(corej+C[ii,None])%28
    a=W[ii[:,None],np.minimum(26,cj)]+8*(corej<z)
    a=np.where(corej==z,3,a)
    a=np.where(j==p[:,None],4+(t%2)[:,None]+8*(p[:,None]<=z),a).T
    red=(S[a[:,None,:],a[None,:,:]]==-1)
    col=np.ones((29,len(ii)),np.uint8); ok=np.ones(len(ii),bool)
    for x in range(27,-1,-1):
        row=np.ones(len(ii),np.uint8)
        for y in range(x+1,29):
            low=(1+col[y])*red[x,y]; high=(1+row)*red[x,y]
            ok &= (low<10)&(high<10)
            np.maximum(row,low,out=row); np.maximum(col[y],high,out=col[y])
    np.bitwise_or.at(masks,ii[ok],np.left_shift(np.uint64(1),t[ok].astype(np.uint64)))
assert Counter(int(m).bit_count() for m in masks)=={6:4,7:60,8:57,9:660,10:8065,11:3772}
groups={c:[i for i in range(len(C)) if C[i]==c] for c in range(14)}
print("representatives by cut:",[(c,len(g),len({int(masks[i]) for i in g})) for c,g in groups.items()],flush=True)

def build(g):
    c=int(C[g[0]]); z=27-c
    allowed=[set(W[g,j].tolist()) for j in range(27)]
    core=[sorted(h+8 for h in a) for a in allowed[c:]]+[[3]]+[sorted(a) for a in allowed[:c]]
    mask=int(np.bitwise_or.reduce(masks[g]))
    slots=[[4+s+8*(p<=z) for s in (0,1) if mask>>(2*p+s)&1] for p in range(29)]
    def moves(p,k):
        if p<28:
            for a in core[p]: yield a,(p+1,k)
        if k<12:
            for a in slots[p]: yield a,(p,k+1)
    layers=[{(0,0)}]
    for i in range(40):
        layers.append({v for u in layers[-1] for a,v in moves(*u)})
    layers[-1]&={(28,12)}
    for i in reversed(range(40)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for a,v in moves(*u))}
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 not in xs: F.append([x for x in xs if x!=-1])
    def flags(ks):
        ks=sorted(ks)
        if len(ks)==1: return {ks[0]:1}
        f={k:var() for k in ks}
        add(*f.values())
        for a,b in combinations(f.values(),2): add(-a,-b)
        return f
    state=[flags(q) for q in layers]; lab=[]
    for i in range(40):
        M={u:[(a,v) for a,v in moves(*u) if v in layers[i+1]] for u in layers[i]}
        f=flags({a for m in M.values() for a,v in m}); lab.append(f)
        for u,ts in M.items():
            st=state[i][u]
            add(-st,*(f[a] for a,v in ts))
            for a,v in ts: add(-st,-f[a],state[i+1][v])
        for v in layers[i+1]:
            add(-state[i+1][v],*(state[i][u] for u,ts in M.items() if any(q==v for a,q in ts)))
    E={}
    for i,j in combinations(range(40),2):
        ps=[(li,lj,status(a,b)) for a,li in lab[i].items() for b,lj in lab[j].items()]
        ss={s for _,_,s in ps}; e=1 if ss=={1} else -1 if ss=={-1} else var()
        E[i,j]=e
        if abs(e)!=1:
            for li,lj,s in ps:
                if s: add(-li,-lj,s*e)
    def atmost(xs,k,enc):
        nonlocal nv
        k-=xs.count(1); xs=[v for v in xs if abs(v)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            F.extend(f.clauses); nv=max(nv,f.nv)
    def OR(xs):
        if not xs: return -1
        if 1 in xs: return 1
        if len(xs)==1: return xs[0]
        v=var(); add(-v,*xs)
        for x in xs: add(-x,v)
        return v
    for h in range(3):
        lv=[OR([v for a,v in f.items() if a%8==h]) for f in lab]
        atmost(lv,9,EncType.seqcounter)
        for i in range(40):
            clause=[lv[i]]
            for j in range(40):
                if i==j: continue
                e=E[min(i,j),max(i,j)]; t=lv[j]
                if -1 in (e,t): continue
                if 1 in (e,t): clause.append(e if t==1 else t)
                else:
                    v=var(); add(-v,t); add(-v,e); clause.append(v)
            add(*clause)
    L,H={},{}
    for width in range(1,40):
        for i in range(40-width):
            j=i+width; e=E[i,j]
            for t in range(2,min(10,width+1)+1):
                l,h=(var(),var()) if t<10 else (-1,-1)
                L[t,i,j],H[t,i,j]=l,h
                if t<10 and width>=t:
                    add(-L[t,i,j-1],l); add(-H[t,i+1,j],h)
                add(e,-(1 if t==2 else H[t-1,i+1,j]),l)
                add(e,-(1 if t==2 else L[t-1,i,j-1]),h)
    two={}
    for i,j in combinations(range(40),2):
        ab=[(E[i,k],E[k,j]) for k in range(i+1,j) if E[i,k]!=-1 and E[k,j]!=-1]
        f=1 if (1,1) in ab else var() if ab else -1; two[i,j]=f
        for a,b in ab: add(-a,-b,f)
    for i,k,j in combinations(range(40),3): add(-E[i,j],-two[i,k],-two[k,j])
    for i in range(40):
        atmost([E[min(i,j),max(i,j)] for j in range(40) if j!=i],27,EncType.seqcounter)
    atmost([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E

def verify(m):
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def alt(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(alt(k,j,t-1,1) for k in range(i+1,j))
        return sum(alt(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(alt(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C5=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a)
           for a,b,c,d,e in combinations(range(40),5))
    return I,R,C5

def solve(g,sec):
    F,E=build(g)
    with Solver(name='g4',bootstrap_with=F) as solver:
        tm=Timer(sec,solver.interrupt); tm.daemon=True; tm.start()
        try: ans=solver.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join()
        if ans:
            model=set(solver.get_model()); m=[0]*40
            for (i,j),e in E.items():
                if e in model: m[i]|=1<<j; m[j]|=1<<i
            ct=verify(m); print("WITNESS blue masks",m,"independent (I,R,C)",ct,flush=True)
            assert ct==(0,0,0)
        return ans,solver.accum_stats()['conflicts']

# Each group formula allows even recombinations of its words and slots.
# UNSAT therefore discharges all original branches in it, without assuming
# that the local union of domains describes the group's words exactly.
dead=set(); pending=[]; tim=[]; sat=False
order=sorted((c for c in groups if groups[c]),key=lambda c:len(groups[c]))
for c in order:
    g=groups[c]
    ans,conf=solve(g,5)
    print("whole cut",c,"size",len(g),"status",ans,"conflicts",conf,flush=True)
    if ans: sat=True; break
    if ans is False: dead.update(g)
    else: tim.append((c,len(g))); pending.append((c,g))
if not sat:
    todo=[]
    for c,g in pending:
        buckets={}
        for i in g: buckets.setdefault(int(masks[i]),[]).append(i)
        todo.extend((c,k,u) for k,u in buckets.items())
    todo.sort(key=lambda t:(-len(t[2]),t[0],t[1]))
    for c,mask,g in todo:
        if monotonic()-start>257: break
        ans,conf=solve(g,min(6,263-(monotonic()-start)))
        print("slot-mask group",c,mask,"size",len(g),"status",ans,"conflicts",conf,flush=True)
        if ans: sat=True; break
        if ans is False: dead.update(g)
        else: tim.append((c,mask,len(g)))
print("joint word-cuts exhausted incl reflections",2*len(dead),"remaining",25236-2*len(dead),
      "timeout group calls",len(tim),"elapsed",round(monotonic()-start,1))
```
