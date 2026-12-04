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

def path6(H):
    for I in combinations(range(len(H)),6):
        deg=sorted(sum((H[v]>>w)&1 for w in I) for v in I)
        if deg!=[1,1,2,2,2,2]: continue
        z=1<<I[0]; mask=sum(1<<v for v in I)
        for _ in range(5):
            for v in tuple(bits(z)): z|=H[v]&mask
        if z==mask: return True
    return False

def project(nums,I):
    z=(nums>>I[0])&1
    for j,i in enumerate(I[1:],1): z|=((nums>>i)&1)<<j
    return z

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')

def tables(N):
    return [[0]+[] for _ in ()] if not N else _tables(N)
def _tables(N):
    tabs=[]
    for base in range(0,len(N),8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|(N[i] if i<len(N) else 0)
        tabs.append(t)
    return tabs

def image(z,tb):
    w=0
    for t,b in zip(tb,z.to_bytes((z.bit_length()+7)//8,'little')): w|=t[b]
    return w

@lru_cache(maxsize=24)
def moves(H):
    T=tuple(combinations_with_replacement(range(len(H)),3)); ix={c:i for i,c in enumerate(T)}
    near=[list(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(near[v] for v in c))})) for c in T]
    return T,ix,M

class Arena:
    def __init__(self,H,base,n,d,forbid=0,parent=None,x=None):
        self.H=H; self.h=h=len(H); self.base=base; self.n=n; self.d=d; self.forbid=forbid
        k=(1<<base)-1
        self.cap=cap=[d-m.bit_count() for m in H]
        left=n-h
        self.slack=slack=sum(cap[i] for i in bits(k&~forbid))-left
        if parent is None:
            nums=np.arange(1,1<<h,dtype=np.int64); keep=np.ones(len(nums),dtype=bool)
            for I in combinations(range(h),5):
                f=bad5.get(sub(H,I))
                if f: keep&=~np.array([bool(f>>j&1) for j in range(32)])[project(nums,I)]
            raw=nums[keep].tolist()
        else:
            j=parent.ix[x]
            raw=[parent.rr[i]|(e<<(h-1)) for e in (0,1) for i in bits(parent.pos[e][j])]
        tight=sum(1<<i for i,c in enumerate(cap) if c<=0)
        self.rr=rr=sorted(y for y in raw if left>0 and y&k and not y&(tight|forbid)
                          and y.bit_count()<=d and (y&k).bit_count()-1<=slack)
        self.ix={y:i for i,y in enumerate(rr)}
        u=len(rr); full=(1<<u)-1
        self.cols=cols=[sum(1<<j for j,y in enumerate(rr) if y>>i&1) for i in range(h)]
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
            near=sum(1<<i for i,c in enumerate(cap) if c==1)
            extra=[(y&k).bit_count()-1 for y in rr]
            ex={a:sum(1<<j for j,b in enumerate(extra) if a+b>slack) for a in set(extra)}
            sat=sum(1<<j for j,y in enumerate(rr) if y.bit_count()>=d)
            for j,y in enumerate(rr):
                inv=ex[extra[j]]
                for i in bits(y&near): inv|=cols[i]
                pos[0][j]&=~inv; pos[1][j]&=~(sat|inv)
                if y.bit_count()>=d: pos[1][j]=0
        self.pos=pos
        self.N=[m|1<<i|(cols[i]<<h) for i,m in enumerate(H)]+[
            y|1<<(h+j)|(pos[1][j]<<h) for j,y in enumerate(rr)]
        self.tabs=tables(self.N)
        self.T,self.it,self.M=moves(H)
        f=(1<<(h+u))-1
        self.S=[f&~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in self.T]
        if min(cap)<0 or slack<0 or (h<n and not rr): self.S=[0]*len(self.T)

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
        return Arena(add(self.H,x),self.base,self.n,self.d,self.forbid,self,x)

def transfer(b,a,marks):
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

def autom(H,a):
    h=len(H)
    G=nx.Graph()
    G.add_nodes_from((v,{'side':v<a}) for v in range(h))
    G.add_edges_from((i,j) for i,j in pairs(h) if H[i]>>j&1)
    return [tuple(iso[i] for i in range(h)) for iso in nx.isomorphism.GraphMatcher(
        G,G,node_match=lambda a,b:a['side']==b['side']).isomorphisms_iter()]

def pm(z,g):
    return sum(1<<g[i] for i in bits(z))

def makebook(root,autos,limit):
    root.close(); h=root.h; books={}; transport={}; stats=Counter()
    for x in sorted(root.rr,key=lambda x:(x.bit_count(),x)):
        if x in transport: continue
        maps={}
        for g in autos: maps.setdefault(pm(x,g),g)
        for y,g in maps.items(): transport[y]=(x,g)
        if monotonic()>limit: continue
        b=root.child(x); ix=transfer(b,root,tuple(range(h))); b.close()
        stabilizer=[g+(h,) for g in autos if pm(x,g)==x]
        done=set()
        for y in sorted(b.rr,key=lambda z:(z.bit_count(),z)):
            if y in done: continue
            if monotonic()>limit: break
            c=b.child(y); iy=transfer(c,b,tuple(range(h+1))); c.close()
            ys={}
            for g in stabilizer: ys.setdefault(pm(y,g),g)
            for z,g in ys.items():
                bit=1<<(h+1+b.ix[z])
                for i,j in enumerate(iy):
                    if not c.S[j]>>(h+1)&1:
                        dest=b.it[tuple(sorted(g[v] for v in b.T[i]))]
                        b.S[dest]&=~bit
            done.update(ys); stats['two-mark orbits']+=1
        b.close(); books[x]=b
        for y,g in maps.items():
            bit=1<<(h+root.ix[y])
            for i,j in enumerate(ix):
                if not b.S[j]>>h&1:
                    dest=root.it[tuple(sorted(g[v] for v in root.T[i]))]
                    root.S[dest]&=~bit
    root.close()
    return books,transport,stats

def solve(H,a,n,d,star,deadline,percase,booktime):
    start=monotonic(); deadline=min(deadline,start+percase)
    base=len(H); mask=(1<<base)-1
    root=Arena(H,base,n,d,int(star))
    autos=autom(H,a)
    books,transport,stats=makebook(root,autos,min(deadline,start+booktime))
    private=() if star else tuple(range(base))
    L=Counter(); digest=sha256(); openex=[]
    def dfs(A,req,seq):
        if monotonic()>=deadline: L['budget']+=1; return
        h=A.h; K=(1<<h)-1; full=(1<<len(A.N))-1
        for v in range(base,h):
            x,g=transport[A.H[v]&mask]
            if x in books: transfer(A,books[x],g+(v,))
        A.close()
        why=''; clause=None
        if not all(A.S): why='empty triple'
        elif any(not A.S[A.it[c]]>>v&1 for c,v in req): why='required state'
        else:
            def consider(w,c=(),tag=2):
                nonlocal clause
                if not w&K:
                    q=(w.bit_count(),tag,c,w)
                    if clause is None or q<clause: clause=q
            for c,v in req:
                for j in A.M[A.it[c]]: consider(A.S[j]&A.N[v],A.T[j],0)
            for c,s in zip(A.T,A.S): consider(s,c,1)
            for i in private:
                if not any((A.H[v]&mask)==1<<i for v in range(base,h)):
                    consider(sum(1<<j for j,y in enumerate(A.rr,h) if y&mask==1<<i))
            for i in range(h):
                for j in range(h):
                    if i!=j: consider(A.N[i]&~(A.N[j]|1<<i|1<<j))
                # Every known antineighbor lies in a component of size >=10.
                # All unmarked vertices must attach to the original anchor.
                rem=full&~A.N[i]; known=rem&K
                while known:
                    fr=reach=known&-known
                    while fr:
                        fr=image(fr,A.tabs)&rem&~reach
                        reach|=fr
                    known&=~reach
                    q=reach>>h; needed=10-(reach&K).bit_count()
                    if needed<=0: continue
                    if not q or needed>n-h: why='small component'; break
                    possible=[k for k in range(base) if A.cols[k]&q]
                    if sum(A.cap[k] for k in possible)<needed: why='component capacity'; break
                    if (q&(q-1))==0:
                        row=A.rr[q.bit_length()-1]
                        if min(A.cap[k] for k in bits(row))<needed: why='component capacity'; break
                    consider(q<<h)
                if why: break
            if not why:
                for i,j in pairs(h):
                    rem=full&~(A.N[i]|A.N[j])
                    if (rem&K).bit_count()<4: consider(rem&~K)
                if clause is None: why='open kernel'
                elif not clause[0]: why='no witness'
                else:
                    _,tag,c,q=clause; labels=tuple(A.rr[j-h] for j in bits(q))
                    digest.update(repr((seq,tag,c,labels)).encode())
                    why='split'
                    for x in labels:
                        if monotonic()>=deadline: L['budget']+=1; continue
                        b=A.child(x); transfer(b,A,tuple(range(h)))
                        dfs(b,req+((c,h),) if tag<2 else req,seq+(x,))
        L[why]+=1; digest.update(repr((seq,why)).encode())
        if why=='open kernel' and len(openex)<1: openex.append((seq,req))
    dfs(root,(),())
    return not (L['budget'] or L['open kernel']),dict(L),digest.hexdigest()[:20],openex

atlas={}
for g in nx.graph_atlas_g():
    if len(g):
        atlas.setdefault(len(g),[]).append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))
def join(A,B):
    a,b=len(A),len(B)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in B)

def census(n,d,seconds,percase,booktime,only=None):
    start=monotonic(); deadline=start+seconds; shapes=Counter(); L=Counter()
    unknown=[]; sample=[]; dig=sha256()
    for a in range(1,d+1):
        for b in range(a,d+1):
            star=a==1
            if only is not None and (a,b) not in only: continue
            if a+b<=3:
                continue
            if not star and 2*(a+b)>n: continue
            # For a dominating star choose all neighbors of the center.
            # Then no unmarked vertex uses a center incidence.
            if star and (d-1)*b<n-b-1: continue
            if (d+1)*(a+b)-2*a*b<n: continue
            if d<max(a,b)+(0 if star else 1): continue
            for i,U in enumerate(atlas[a]):
                for j,V in enumerate(atlas[b]):
                    if a==b and i>j: continue
                    H=join(U,V); cap=[d-m.bit_count() for m in H]
                    if min(cap)<0 or sum(cap[int(star):])<n-a-b: continue
                    if not star and min(cap)<1: continue
                    if star and any(m.bit_count()==b-1 for m in V):
                        L['center lacks private neighbor']+=1; continue
                    if path6(U) or path6(V):
                        L['anchor P6']+=1; continue
                    shapes[a,b]+=1
                    if monotonic()>deadline:
                        unknown.append((a,b,i,j,'not tried')); continue
                    ok,data,dig1,ex=solve(H,a,n,d,star,deadline,percase,booktime)
                    L.update(data); dig.update(repr((a,b,i,j,data,dig1)).encode())
                    if not ok:
                        unknown.append((a,b,i,j,data))
                        if ex and not sample: sample=[(H,ex)]
    print("minimum counterexample biclique census, n/degree cap",n,d,
          "side patterns",sorted(shapes.items()),"total",sum(shapes.values()),
          "unresolved",len(unknown),"first",unknown[:12],"ledger",dict(L),
          "open core",sample,"digest",dig.hexdigest(),"sec",round(monotonic()-start,2),flush=True)

for n,secs in ((24,68),(23,52),(22,38)):
    census(n,6,secs,12 if n==24 else 4,0.65)
# Higher cap first on the nonstar shapes; a star is not silently discarded
# or counted as a win when it is outside this run's explicit shape list.
census(24,7,67,2.2,0.35,{(a,b) for a in range(2,7) for b in range(a,7)})
```
