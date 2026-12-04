```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def add(H,m):
    return tuple(a|(((m>>i)&1)<<len(H)) for i,a in enumerate(H))+(m,)

@lru_cache(None)
def pairs(k): return tuple(combinations(range(k),2))

bad5={}; bad4=({}, {})
for p in permutations(range(6)):
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    for k in (4,5):
        f=sum(1<<j for j,e in enumerate(pairs(k)) if e in E)
        x=sum(1<<i for i in range(k) if (i,k) in E)
        if k==5: bad5[f]=bad5.get(f,0)|1<<x
        else:
            y=sum(1<<i for i in range(k) if (i,5) in E)
            bad4[int((4,5) in E)].setdefault(f,[0]*16)[x]|=1<<y

def code(H,I):
    return sum(1<<j for j,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

def pack(z):
    return int.from_bytes(np.packbits(z,bitorder='little').tobytes(),'little')

def project(nums,I):
    z=(nums>>I[0])&1
    for j,i in enumerate(I[1:],1): z|=((nums>>i)&1)<<j
    return z

def table(N):
    tabs=[]
    for base in range(0,len(N),8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|(N[i] if i<len(N) else 0)
        tabs.append(t)
    return tabs

def image(s,tabs):
    z=0
    for i,b in enumerate(s.to_bytes((s.bit_length()+7)//8,'little')):
        z|=tabs[i][b]
    return z

class Context:
    def __init__(self,H,h0,n,d,cost,rr=None,prev=None):
        self.H=H; self.h0=h0; self.n=n; self.d=d; self.cost=cost
        h=len(H); self.h=h; mask=(1<<h0)-1
        self.cap=cap=tuple(d-z.bit_count() for z in H)
        left=n-h
        self.slack=slack=sum(cap[:h0])-cost*left
        if n>100: self.slack=slack=10**6
        if rr is None:
            nums=np.arange(1,1<<h,dtype=np.int64)
            keep=np.ones(len(nums),dtype=bool)
            for I in combinations(range(h),5):
                f=bad5.get(code(H,I))
                if f: keep&=~np.array([bool(f>>j&1) for j in range(32)])[project(nums,I)]
            rr=nums[keep].tolist()
        tight=sum(1<<i for i,c in enumerate(cap) if c<=0)
        self.rr=rr=[x for x in rr if left>0 and x&mask and not x&tight and x.bit_count()<=d
                    and (x&mask).bit_count()-cost<=slack]
        self.rowidx={x:i for i,x in enumerate(rr)}
        u=len(rr); full=(1<<u)-1
        if not u or left<2:
            self.pos=([0]*u,[0]*u)
        else:
            if prev is None: pos=([full]*u,[full]*u)
            else:
                parent=prev
                K=(1<<(h-1))-1
                oldids=[parent.rowidx[x&K] for x in rr]
                groups=[0]*len(parent.rr)
                for i,j in enumerate(oldids): groups[j]|=1<<i
                tabs=table(groups)
                pos=tuple([image(old[j],tabs) for j in oldids] for old in parent.pos)
            nums=np.array(rr,dtype=np.int64)
            I4=(combinations(range(h),4) if prev is None else
                (I+(h-1,) for I in combinations(range(h-1),3)))
            for I in I4:
                f=code(H,I)
                if f not in bad4[0] and f not in bad4[1]: continue
                z=project(nums,I)
                groups=[pack(z==i) for i in range(16)]
                lz=z.tolist()
                for e in (0,1):
                    if f not in bad4[e]: continue
                    invalid=[~sum(groups[v] for v in bits(m)) for m in bad4[e][f]]
                    pos[e][:]=[a&invalid[b] for a,b in zip(pos[e],lz)]
            near=sum(1<<i for i,c in enumerate(cap) if c==1)
            cols=[sum(1<<j for j,x in enumerate(rr) if x>>i&1) for i in range(h)]
            extra=[(x&mask).bit_count()-cost for x in rr]
            ex={a:sum(1<<j for j,b in enumerate(extra) if a+b>slack) for a in set(extra)}
            sat=sum(1<<j for j,x in enumerate(rr) if x.bit_count()>=d)
            for i,x in enumerate(rr):
                invalid=ex[extra[i]]
                for j in bits(x&near): invalid|=cols[j]
                pos[0][i]&=~invalid
                pos[1][i]&=~(sat|invalid)
                if x.bit_count()>=d: pos[1][i]=0
            self.pos=pos

    def child(self,x):
        j=self.rowidx[x]; h=self.h
        rr=[self.rr[i]|(e<<h) for e in (0,1) for i in bits(self.pos[e][j])]
        # If exactly one free vertex remains, this was its selection.
        return Context(add(self.H,x),self.h0,self.n,self.d,self.cost,rr,self)

@lru_cache(maxsize=6)
def copmoves(H):
    T=tuple(combinations_with_replacement(range(len(H)),3)); ix={c:i for i,c in enumerate(T)}
    near=[tuple(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[tuple(sorted({ix[tuple(sorted(t))] for t in product(*(near[v] for v in c))})) for c in T]
    return T,ix,M

def evaluate(A,req,cycle,private,minimum):
    H=A.H; h=A.h; rr=A.rr; n=A.n
    K=(1<<h)-1; full=(1<<(h+len(rr)))-1; mask=(1<<A.h0)-1
    if min(A.cap)<0 or A.slack<0 or (h<n and not rr): return 'capacity',()
    cols=[sum(1<<j for j,x in enumerate(rr,h) if x>>i&1) for i in range(h)]
    N=[m|1<<i|cols[i] for i,m in enumerate(H)]
    N += [x|1<<(h+i)|(A.pos[1][i]<<h) for i,x in enumerate(rr)]
    tabs=table(N)
    best=None
    def consider(v,c,tag):
        nonlocal best
        if not v&K:
            z=(v.bit_count(),tag,c,v)
            if best is None or z<best: best=z
    for i in private:
        if not any((H[j]&mask)==1<<i for j in range(A.h0,h)):
            consider(sum(1<<(h+j) for j,x in enumerate(rr) if x&mask==1<<i),(),2)
    if minimum:
        for i in range(h):
            for j in range(h):
                if i!=j:
                    q=(N[i]&~(N[j]|1<<i))&~(1<<j)
                    consider(q,(),2)
        for i,j in combinations(range(h),2):
            R=full&~(N[i]|N[j])
            if (R&K).bit_count()<4: consider(R&~K,(),2)
        for i,m in enumerate(H):
            if m.bit_count()<n-20: continue
            R=full&~N[i]; known=R&K
            for u in bits(known):
                # If two known antineighbors cannot connect in four known
                # steps, locate the first new vertex of a length <=4 path.
                D=[1<<u]
                for _ in range(4): D.append(image(D[-1],tabs)&known)
                for w in bits(known&~D[-1]):
                    W=1<<w; cand=0
                    for j in range(3,-1,-1):
                        cand|=image(D[j],tabs)&W
                        W=image(W,tabs)&R
                    consider(cand&R&~K,(),2)
    if best is not None and best[0]==0: return 'structural contradiction',()
    T,ix,M=copmoves(H)
    S=[full&~(N[a]|N[b]|N[c]) for a,b,c in T]
    if cycle:
        for c,x in (((0,2,4),42),((1,3,5),21)):
            ok=sum(1<<i for i in range(6,h) if H[i]&63==x)
            ok|=sum(1<<(h+j) for j,m in enumerate(rr) if m&63==x)
            S[ix[c]]&=ok
    reqi=[(ix[c],r) for c,r in req]
    while all(S):
        if any(not S[i]>>r&1 for i,r in reqi): return 'required state loses',()
        U={s:image(s,tabs) for s in set(S)}
        V=[U[s] for s in S]; new=[]
        for s,ds in zip(S,M):
            for i in ds:
                s&=V[i]
                if not s: break
            new.append(s)
        if new==S: break
        S=new
    if not all(S): return 'empty initial placement',()
    for i,r in reqi:
        for j in M[i]: consider(S[j]&N[r],T[j],0)
    for c,s in zip(T,S): consider(s,c,1)
    if best is None: return 'open kernel',()
    cnt,tag,c,q=best
    return (tag,c),tuple(rr[j-h] for j in bits(q))

def search(H,h0,n,d,cost,req,cycle,private,minimum,seconds,maxh,label):
    start=monotonic(); deadline=start+seconds
    ledger=Counter(); depth=Counter(); dig=sha256(); openex=[]; maxrows=0
    def dfs(A,req,seq):
        nonlocal maxrows
        maxrows=max(maxrows,len(A.rr))
        if monotonic()>deadline:
            ledger['budget frontier']+=1; return
        why,Q=evaluate(A,req,cycle,private,minimum)
        dig.update(repr((seq,why,Q)).encode()); depth[len(A.H)]+=1
        if isinstance(why,str):
            ledger[why]+=1
            if why=='open kernel' and len(openex)<3: openex.append((seq,req))
            return
        if len(A.H)>=maxh:
            ledger['depth frontier']+=1
            if len(openex)<3: openex.append((seq,why,Q))
            return
        ledger['branches']+=1
        tag,c=why
        for x in Q:
            if monotonic()>deadline: ledger['budget frontier']+=1; continue
            dfs(A.child(x),req+((c,A.h),) if tag!=2 else req,seq+(x,))
    dfs(Context(H,h0,n,d,cost),req,())
    print(label,'minimum only',minimum,'nodes by mark count',sorted(depth.items()),
          'ledger',dict(ledger),'first unresolved',openex[:1],'max rows',maxrows,
          'digest',dig.hexdigest(),'sec',round(monotonic()-start,2),flush=True)
    return not any(ledger[k] for k in ('budget frontier','depth frontier','open kernel'))

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
H=add(add(C,42),21|64)
req=(((0,2,4),6),((1,3,5),7))
full=search(H,6,24,13,2,req,True,(),True,100,20,'C6 order 24 degree <=13')
if full:
    search(H,6,10000,10000,2,req,True,(),False,50,17,'C6 no incidence cap')
else:
    search(H,6,24,10,2,req,True,(),True,45,19,'C6 order 24 degree <=10')
for n,d in ((23,12),(22,11)):
    search(H,6,n,d,2,req,True,(),True,18,17,('C6 replay',n,d))

import networkx as nx
atlas={}
for g in nx.graph_atlas_g():
    if len(g): atlas.setdefault(len(g),[]).append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))
def join(A,B):
    a,b=len(A),len(B)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in B)
for a,b in ((2,4),(3,5),(2,5),(1,4)):
    for i,U in enumerate(atlas[a]):
        for j,V in enumerate(atlas[b]):
            base=join(U,V); cap=[6-m.bit_count() for m in base]
            if min(cap)<0 or sum(cap)<24-a-b: continue
            priv=tuple(range(0 if a>1 else a,a+b))
            search(base,a+b,24,6,1,(),False,priv,True,2.1,14,
                   ('independent minimal biclique',a,b,'side atlas indices',i,j))
```
