```python
from itertools import product, combinations
from collections import Counter
import numpy as np
from time import monotonic

V=range(14); N=16383; X=127; Y=N^X
out=[4]*7+[5]*7; ind=[5]*7+[4]*7
def mask(it): return sum(1<<int(i) for i in it)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def transpose(rows):
    a=[0]*14
    for i,r in enumerate(rows):
        for j in bits(r): a[j]|=1<<i
    return a
def choices():
    # The four ordinary vertices on either side can be permuted independently.
    from itertools import combinations_with_replacement
    for part in (0,7):
        a=[]
        for sig in combinations_with_replacement(range(4),4):
            ids=[part+i for i in (0,1,4,6)]
            a.append((mask(i for i,s in zip(ids,sig) if s&1),
                      mask(i for i,s in zip(ids,sig) if s&2)))
        yield a
cs,ds=choices()
S1=mask([2,5,12]); S2=mask([5,9,12])
def shape_gen():
    for (a,b),(c,d),i,j in product(cs,ds,range(2),range(2)):
        L=a|c|(1<<9)|(i<<10); T=b|d|(1<<10)|(j<<3)
        R=N^(L|S1); U=N^(T|S2)
        yield L,R,T,U
def base(L,R,T,U):
    hi=[N^(1<<i) for i in V]; lo=[0]*14
    for l,r,u,v in ((L,R,9,3),(T,U,10,2)):
        for i in bits(l): hi[i]&=~r
        hi[u]|=1<<v; lo[u]|=1<<v
    # Neither distinguished arc may cross the other cut.
    if any((l>>u)&(r>>v)&1 for l,r,u,v in ((L,R,10,2),(T,U,9,3))): return
    return lo,hi
def margins(lo,hi):
    while True:
        old=(tuple(lo),tuple(hi))
        for deg in (out,ind):
            for i,t in enumerate(deg):
                a=lo[i].bit_count(); b=hi[i].bit_count()
                if a>t or b<t or lo[i]&~hi[i]: return False
                if a==t: hi[i]=lo[i]
                if b==t: lo[i]=hi[i]
            lo[:]=transpose(lo); hi[:]=transpose(hi)
        for ii,m,mn,mx in ((range(7),Y,4,6),(range(7,14),X,11,13)):
            a=sum((lo[i]&m).bit_count() for i in ii)
            b=sum((hi[i]&m).bit_count() for i in ii)
            if a>mx or b<mn: return False
            if a==mx:
                for i in ii: hi[i]&=~m|lo[i]
            if b==mn:
                for i in ii: lo[i]|=m&hi[i]
        if old==(tuple(lo),tuple(hi)): return True
def forest(lo):
    par=list(V)
    def root(u):
        while par[u]!=u: u=par[u]
        return u
    for i in range(7,14):
        for j in bits(lo[i]&X):
            u,v=root(i),root(j)
            if u==v: return False
            par[u]=v
    return True
ds3=[mask(s) for s in combinations(V,3)]
def strong(hi):
    for adj in (hi,transpose(hi)):
        for s in ds3:
            live=N^s; seen=todo=live&-live
            while todo:
                b=todo&-todo
                new=adj[b.bit_length()-1]&live&~seen
                seen|=new; todo=(todo^b)|new
            if seen!=live: return False
    return True

A=np.arange(N+1,dtype=np.uint16)
pc=np.array([i.bit_count() for i in range(N+1)],dtype=np.uint8)
LL=[]; RR=[]
for s in ds3:
    v=N^s
    l=(v-1)&v
    while l:
        r=v^l
        if l&Y and r&X and l.bit_count()>=2 and r.bit_count()>=2:
            LL.append(l); RR.append(r)
        l=(l-1)&v
LL=np.array(LL,dtype=np.uint16); RR=np.array(RR,dtype=np.uint16)
def flags(mins,maxs,degree,heavy):
    # For shore A, bound degree across from/to the opposite shore.
    # bad = impossible even for the unique crossing; req = its endpoint forced.
    bad=np.zeros(len(A),dtype=np.uint16); req=bad.copy()
    for i,(l,h,t) in enumerate(zip(mins,maxs,degree)):
        f=pc[A&l]; cap=pc[(A^N)&h]
        required=(f!=0)|(cap<t)
        bad|=(((f>=2)|(cap+1<t)) if heavy>>i&1 else required).astype(np.uint16)<<i
        req|=required.astype(np.uint16)<<i
    return bad,req
def private_options(lo,hi):
    br,qr=flags(transpose(lo),transpose(hi),ind,X)
    bl,ql=flags(lo,hi,out,Y)
    ok=((LL&bl[RR])==0)&((RR&br[LL])==0)
    l,r=LL[ok],RR[ok]
    q=l&ql[r]; p=r&qr[l]
    ok=(pc[q]<=1)&(pc[p]<=1)
    l,r,q,p=l[ok],r[ok],q[ok],p[ok]
    tails=np.where(q,q,l&Y); heads=np.where(p,p,r&X)
    return [int(np.bitwise_or.reduce(heads[(tails&(1<<i))!=0],initial=0))&hi[i]&X
            for i in range(7,14)]

start=monotonic()
stats=Counter(); survivors=[]
for shape in shape_gen():
    stats['shapes']+=1
    obj=base(*shape)
    if obj is None: continue
    lo,hi=obj
    if not margins(lo,hi): continue
    stats['degree']+=1
    if not forest(lo): continue
    stats['forest']+=1
    if not strong(hi): continue
    stats['strong support']+=1
    survivors.append((shape,lo,hi))
print("canonical shape census",stats,"time",round(monotonic()-start,2),flush=True)
# Peel heavy arcs for which NO degree-compatible private rectangle is possible.
# This is only a necessary test, not a certificate of a completion.
import random
random.Random(145).shuffle(survivors)
passed=[]; peel=Counter()
for shape,l,h in survivors:
    if monotonic()-start>265: break
    lo=l.copy(); hi=h.copy(); rounds=0
    while True:
        opt=private_options(lo,hi)
        if any(lo[i]&X&~opt[i-7] for i in range(7,14)):
            peel['forced unprivatable']+=1; break
        if all((hi[i]&X)==opt[i-7] for i in range(7,14)):
            peel['fixed point']+=1; passed.append(shape); break
        for i in range(7,14): hi[i]=(hi[i]&Y)|opt[i-7]
        rounds+=1
        if not margins(lo,hi) or not forest(lo) or not strong(hi):
            peel['peeled infeasible']+=1; break
    if sum(peel.values())%500==0: print("screened",sum(peel.values()),dict(peel),flush=True)
print("screened",dict(peel),"out of",len(survivors),"time",round(monotonic()-start,2))
print("example surviving ordered shores (L1,R1,L2,R2):",passed[:5])
```
