```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np
import networkx as nx

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(H,x):
    return tuple(m|(((x>>i)&1)<<len(H)) for i,m in enumerate(H))+(x,)

@lru_cache(None)
def pairs(n): return tuple(combinations(range(n),2))

bad5={}; bad4=({}, {})
for p in permutations(range(6)):
    E={tuple(sorted(q)) for q in zip(p,p[1:])}
    for k in (4,5):
        f=sum(1<<j for j,e in enumerate(pairs(k)) if e in E)
        x=sum(1<<i for i in range(k) if (i,k) in E)
        if k==5: bad5[f]=bad5.get(f,0)|1<<x
        else:
            y=sum(1<<i for i in range(k) if (i,5) in E)
            bad4[int((4,5) in E)].setdefault(f,[0]*16)[x]|=1<<y

def sub(H,I):
    return sum(1<<j for j,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

def project(nums,I):
    z=(nums>>I[0])&1
    for j,i in enumerate(I[1:],1): z|=((nums>>i)&1)<<j
    return z

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')

def tables(N):
    tabs=[]
    for base in range(0,len(N),8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|(N[i] if i<len(N) else 0)
        tabs.append(t)
    return tabs

def image(z,tabs):
    w=0
    for t,b in zip(tabs,z.to_bytes((z.bit_length()+7)//8,'little')): w|=t[b]
    return w

@lru_cache(maxsize=32)
def cmoves(H):
    T=tuple(combinations_with_replacement(range(len(H)),3)); ix={c:i for i,c in enumerate(T)}
    near=[list(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(near[v] for v in c))})) for c in T]
    return T,ix,M

class Arena:
    def __init__(self,H,base,n,d,parent=None,x=None,forbid=0):
        self.H=H; self.h=h=len(H); self.base=base; self.n=n; self.d=d; self.forbid=forbid
        k=(1<<base)-1; finite=n is not None
        cap=[d-m.bit_count() if finite else 10**5 for m in H]
        left=n-h if finite else 10**5
        slack=sum(cap[i] for i in bits(k&~forbid))-left if finite else 10**6
        if parent is None:
            nums=np.arange(1,1<<h,dtype=np.int64); keep=np.ones(len(nums),dtype=bool)
            for I in combinations(range(h),5):
                f=bad5.get(sub(H,I))
                if f: keep&=~np.array([bool(f>>j&1) for j in range(32)])[project(nums,I)]
            raw=nums[keep].tolist()
        else:
            ix=parent.ix[x]
            raw=[parent.rr[j]|(e<<(h-1)) for e in (0,1) for j in bits(parent.pos[e][ix])]
        tight=sum(1<<i for i,c in enumerate(cap) if c<=0)
        self.rr=rr=sorted(y for y in raw if left>0 and y&k and not y&(tight|forbid)
                          and (not finite or y.bit_count()<=d) and (y&k).bit_count()-1<=slack)
        self.ix={y:i for i,y in enumerate(rr)}
        u=len(rr); full=(1<<u)-1
        if parent is None: pos=([full]*u,[full]*u)
        else:
            ids=[parent.ix[y&((1<<(h-1))-1)] for y in rr]
            groups=[0]*len(parent.rr)
            for i,j in enumerate(ids): groups[j]|=1<<i
            tb=tables(groups); cache={}
            def lift(z):
                if z not in cache: cache[z]=image(z,tb)
                return cache[z]
            pos=tuple([lift(o[i]) for i in ids] for o in parent.pos)
        if left<2: pos=([0]*u,[0]*u)
        elif u:
            nums=np.array(rr,dtype=np.int64)
            Is=(combinations(range(h),4) if parent is None else
                (I+(h-1,) for I in combinations(range(h-1),3)))
            for I in Is:
                f=sub(H,I)
                if f not in bad4[0] and f not in bad4[1]: continue
                z=project(nums,I); g=[pack(z==i) for i in range(16)]; lab=z.tolist()
                for e in (0,1):
                    if f in bad4[e]:
                        inv=[~sum(g[j] for j in bits(y)) for y in bad4[e][f]]
                        pos[e][:]=[w&inv[b] for w,b in zip(pos[e],lab)]
            if finite:
                near=sum(1<<i for i,c in enumerate(cap) if c==1)
                cols=[sum(1<<j for j,y in enumerate(rr) if y>>i&1) for i in range(h)]
                extra=[(y&k).bit_count()-1 for y in rr]
                ex={a:sum(1<<j for j,b in enumerate(extra) if a+b>slack) for a in set(extra)}
                sat=sum(1<<j for j,y in enumerate(rr) if y.bit_count()>=d)
                for j,y in enumerate(rr):
                    inv=ex[extra[j]]
                    for i in bits(y&near): inv|=cols[i]
                    pos[0][j]&=~inv; pos[1][j]&=~(sat|inv)
                    if y.bit_count()>=d: pos[1][j]=0
        self.pos=pos
        cols=[sum(1<<j for j,y in enumerate(rr,h) if y>>i&1) for i in range(h)]
        self.N=[m|1<<i|cols[i] for i,m in enumerate(H)]+[
            y|1<<(h+j)|(pos[1][j]<<h) for j,y in enumerate(rr)]
        self.tabs=tables(self.N)
        self.T,self.it,self.M=cmoves(H)
        f=(1<<(h+u))-1
        self.S=[f&~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in self.T]
        if min(cap)<0 or slack<0 or (finite and h<n and not rr): self.S=[0]*len(self.T)

    def close(self):
        while all(self.S):
            im={s:image(s,self.tabs) for s in set(self.S)}
            U=[im[s] for s in self.S]; new=[]
            for s,ds in zip(self.S,self.M):
                for j in ds:
                    s&=U[j]
                    if not s: break
                new.append(s)
            if new==self.S: return
            self.S=new
        self.S=[0]*len(self.S)

    def child(self,x):
        return Arena(add(self.H,x),self.base,self.n,self.d,self,x,self.forbid)

def transfer(b,a,marks):
    # Intersect the larger arena with valid upper bounds from the smaller
    # marked induced graph, in the order specified by marks.
    loc={v:i for i,v in enumerate(marks)}; h=a.h
    def comp(z): return sum(((z>>v)&1)<<i for i,v in enumerate(marks))
    labels=[loc[i] if i in loc else h+a.ix[comp(z)] for i,z in enumerate(b.H)]
    labels.extend(h+a.ix[comp(z)] for z in b.rr)
    g=[0]*len(a.N)
    for i,j in enumerate(labels): g[j]|=1<<i
    tabs=tables(g); cache={}; ix=[]
    for c,s in zip(a.T,a.S):
        j=b.it[tuple(sorted(marks[v] for v in c))]; ix.append(j)
        if s not in cache: cache[s]=image(s,tabs)
        b.S[j]&=cache[s]
    return ix

def book(a,limit):
    a.close(); h=a.h; out={}; counts=Counter()
    for x in sorted(a.rr,key=lambda x:(x.bit_count(),x)):
        if monotonic()>limit: break
        b=a.child(x); ix=transfer(b,a,tuple(range(h))); b.close()
        for y in sorted(b.rr,key=lambda y:(y.bit_count(),y)):
            if monotonic()>limit: break
            c=b.child(y); iy=transfer(c,b,tuple(range(h+1))); c.close()
            bit=1<<(h+1+b.ix[y])
            for i,j in enumerate(iy):
                if not c.S[j]>>(h+1)&1: b.S[i]&=~bit
            counts['second marks']+=1
        b.close(); out[x]=b
        bit=1<<(h+a.ix[x])
        for i,j in enumerate(ix):
            if not b.S[j]>>h&1: a.S[i]&=~bit
    a.close()
    return out,counts

def solve(H,n,d,minimum,private,forbid,budget,book_budget,maxh):
    start=monotonic(); deadline=start+budget
    root=Arena(H,len(H),n,d,forbid=forbid)
    books,stats=book(root,start+book_budget)
    depth=Counter(); ledger=Counter(); log=sha256(); openex=[]
    base=len(H); basemask=(1<<base)-1
    def dfs(a,req,seq):
        if monotonic()>deadline: ledger['budget']+=1; return
        h=a.h; K=(1<<h)-1
        for v in range(base,h):
            b=books.get(a.H[v]&basemask)
            if b is not None: transfer(a,b,tuple(range(base))+(v,))
        a.close(); depth[h]+=1
        if not all(a.S): why='empty triple'
        elif any(not a.S[a.it[c]]>>r&1 for c,r in req): why='required state'
        else:
            choices=[]
            def consider(w,c,tag):
                if not w&K: choices.append((w.bit_count(),tag,c,w))
            for c,r in req:
                for j in a.M[a.it[c]]: consider(a.S[j]&a.N[r],a.T[j],0)
            for c,s in zip(a.T,a.S): consider(s,c,1)
            for i in private:
                if not any((a.H[v]&basemask)==1<<i for v in range(base,h)):
                    consider(sum(1<<j for j,y in enumerate(a.rr,h) if y&basemask==1<<i),(),2)
            if minimum:
                for i in range(h):
                    for j in range(h):
                        if i!=j: consider(a.N[i]&~(a.N[j]|1<<i|1<<j),(),2)
                for i,j in combinations(range(h),2):
                    R=((1<<len(a.N))-1)&~(a.N[i]|a.N[j])
                    if (R&K).bit_count()<4: consider(R&~K,(),2)
            if not choices: why='open kernel'
            else:
                count,tag,c,q=min(choices)
                why='structural contradiction' if not count else 'depth' if h>=maxh else 'split'
                log.update(repr((seq,tag,c,tuple(a.rr[j-h] for j in bits(q)))).encode())
                if why=='split':
                    for j in bits(q):
                        if monotonic()>deadline: ledger['budget']+=1; continue
                        x=a.rr[j-h]; b=a.child(x); transfer(b,a,tuple(range(h)))
                        dfs(b,req+((c,h),) if tag<2 else req,seq+(x,))
        ledger[why]+=1; log.update(repr((seq,why)).encode())
        if why in ('open kernel','depth') and not openex: openex.append((seq,req))
    dfs(root,(),())
    ok=not any(ledger[key] for key in ('budget','depth','open kernel'))
    return ok,(len(books),stats['second marks'],dict(depth),dict(ledger),openex,log.hexdigest()[:20],round(monotonic()-start,2))

def join(A,B):
    a,b=len(A),len(B)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in B)
atlas={}
for g in nx.graph_atlas_g():
    if len(g):
        atlas.setdefault(len(g),[]).append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))

# Unbounded order and degree. Four connected anchor vertices admit a
# particularly strong switching test: triples omitting i can move to
# triples omitting j by sliding along an i-j path, all in one cop turn.
seen=set()
for a,b in ((1,3),(2,2)):
    for U in atlas[a]:
        for V in atlas[b]:
            H=join(U,V)
            sig=min(tuple(sum(1<<j for j,w in enumerate(g) if H[v]>>w&1) for v in g)
                    for g in permutations(range(4)))
            if sig in seen: continue
            seen.add(sig)
            result=solve(H,None,None,False,(),0,17,3,15)
            print("unbounded four-vertex dominating join",H,result,flush=True)

# Exact n=24, Delta<=6. A star is treated by its center's COMPLETE
# neighborhood, not an independent set: all internal leaf graphs and
# all possible center degrees are covered, no private-leaf assumption.
# R=G-N[v] is connected in a minimum counterexample and Delta(R)<=5,
# since every r in R has a leaf neighbor. Check R's allowed anchor types.
for s in range(4,7):
    m=23-s
    inner=[(a,b) for a in range(1,6) for b in range(a,6)
           if 6*(a+b)-2*a*b>=m and a+b<=m]
    print("radius-two center degree",s,"residual order",m,"inner C6 capacity",15,
          "inner biclique shapes",inner,flush=True)
start=monotonic()
for s in range(4,7):
    led=Counter(); details=[]; covered=0; total=0
    for j,V in enumerate(atlas[s]):
        H=join((0,),V)
        if sum(6-H[i].bit_count() for i in range(1,s+1))<23-s: continue
        if any(V[i]==((1<<s)-1)^(1<<i) for i in range(s)):
            led['center has no private neighbor vs universal leaf']+=1; continue
        total+=1
        if monotonic()-start>120: continue
        ok,data=solve(H,24,6,True,(),1,2.0,0.55,14)
        covered+=1; led['excluded' if ok else 'unresolved']+=1
        details.append((j,ok,data[3],data[5]))
    print("independent dominating-star census",s,"eligible/tried",total,covered,
          "ledger",dict(led),"pattern ledger",details,flush=True)
```
