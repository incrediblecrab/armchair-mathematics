```python
from itertools import combinations, product, permutations
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import numpy as np
import networkx as nx

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(v,R,k):
        if k==6: return True
        tail=R&~A[v]&~(1<<v)
        return any(go(w,tail,k+1) for w in bits(R&A[v]))
    f=(1<<len(A))-1
    return any(go(i,f^(1<<i),1) for i in range(len(A)))

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
@lru_cache(None)
def option(H,x,y):
    return sum(1<<e for e in (0,1) if not p6(add(add(H,x),y|(e<<len(H)))))
def edge(G,i,j):
    G[i]|=1<<j; G[j]|=1<<i

# Turn 7's two-round marked-robber certificate applies to EVERY winning
# robber state with the cops on alternating vertices. After the legal
# switch (0,2,4)->(1,3,5) the reply must therefore be a DIFFERENT vertex
# of trace 21 adjacent to the starting trace-42 robber. Choose those two
# actual vertices as representatives: both particular states must survive.
def kernel(F,B,rr,marked):
    n=len(F); full=(1<<n)-1
    safe=np.array([full&~(m|1<<i) for i,m in enumerate(F)],dtype=np.uint32)
    S=safe[:,None,None]&safe[None,:,None]&safe[None,None,:]
    req=[]
    if marked:
        for c,m in (((0,2,4),42),((1,3,5),21)):
            ok=sum(1<<(6+i) for i,z in enumerate(rr) if z==m)
            for t in permutations(c): S[t]&=np.uint32(ok)
            req.append((c,1<<(6+rr.index(m))))
    def stop():
        if not S.all(): return 'empty placement'
        if any(not int(S[c])&b for c,b in req): return 'marked state lost'
        return ''
    why=stop()
    if why: return why,0
    M=[list(bits(m|1<<i)) for i,m in enumerate(F)]
    tabs=[]
    for base in range(0,n,8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|((B[i]|1<<i) if i<n else 0)
        tabs.append(np.array(t,dtype=np.uint32))
    rd=0
    while True:
        U=tabs[0][S&255]
        for j,t in enumerate(tabs[1:],1): U|=t[(S>>(8*j))&255]
        for j in range(3):
            X=U.swapaxes(0,j)
            U=np.stack([np.bitwise_and.reduce(X[ds],axis=0) for ds in M]).swapaxes(0,j)
        T=S&U
        if np.array_equal(T,S): return 'open',rd
        rd+=1; S=T
        why=stop()
        if why: return why,rd

def partial(H,rr,d,marked):
    h=len(H); n=h+len(rr)
    A=H
    for m in rr: A=add(A,m)
    F=list(A); B=list(A)
    for i,j in combinations(range(len(rr)),2):
        o=option(H,rr[i],rr[j])
        if not o: return None
        if o==2: edge(F,i+h,j+h)
        if o&2: edge(B,i+h,j+h)
    if marked:
        i=6+rr.index(21); j=6+rr.index(42)
        if not B[i]>>j&1: return None
        edge(F,i,j)
    return F,B

def smallcomp(F,B):
    full=(1<<len(F))-1
    for h,m in enumerate(F):
        rem=full&~(m|1<<h); must=rem&~B[h]
        while rem and must&rem:
            fr=reach=(must&rem)&-(must&rem)
            while fr:
                z=0
                for j in bits(fr): z|=B[j]
                fr=z&rem&~reach; reach|=fr
            if reach.bit_count()<10: return True
            rem&=~reach
    return False

# Three exterior vertices plus three anchor vertices. For a fixed trace
# multiset, a six-set constraint is enforced on individual vertices, not
# by equating all edges with the same trace pair.
pairs3=((0,1),(0,2),(1,2))
bad={}
for t in permutations(range(6)):
    E={tuple(sorted(e)) for e in zip(t,t[1:])}
    f=sum(1<<j for j,e in enumerate(pairs3) if e in E)
    cols=tuple(sum(1<<i for i in range(3) if (i,z) in E) for z in (3,4,5))
    v=sum(1<<j for j,(a,b) in enumerate(pairs3) if (3+a,3+b) in E)
    k=(f,)+cols; bad[k]=bad.get(k,0)|1<<v
eon=tuple(sum(1<<z for z in range(8) if z>>j&1) for j in range(3))
@lru_cache(maxsize=40000)
def local3(H,x,y,z):
    allow=255
    for I in combinations(range(len(H)),3):
        f=sum(1<<j for j,(a,b) in enumerate(pairs3) if H[I[a]]>>I[b]&1)
        cols=tuple(sum(((m>>i)&1)<<j for j,i in enumerate(I)) for m in (x,y,z))
        allow&=~bad.get((f,)+cols,0)
    return allow

def screen(H,rr,d,marked,F,B,strong=False):
    h=len(H); n=len(F); full=(1<<n)-1
    cs=[]
    if strong:
        for i,j,k in combinations(range(h,n),3):
            a=local3(H,rr[i-h],rr[j-h],rr[k-h])
            if a!=255: cs.append((a,((i,j),(i,k),(j,k))))
    while True:
        changed=False
        for i,m in enumerate(F):
            if m.bit_count()>d: return 'forced degree'
            if m.bit_count()==d and B[i]!=m:
                for j in bits(B[i]&~m): B[j]&=~(1<<i)
                B[i]=m; changed=True
        for mask,pp in cs:
            a=mask
            for z,(i,j) in enumerate(pp):
                if F[i]>>j&1: a&=eon[z]
                elif not B[i]>>j&1: a&=255^eon[z]
            if not a: return 'ternary contradiction'
            for z,(i,j) in enumerate(pp):
                if (B[i]^F[i])>>j&1:
                    if not a&eon[z]:
                        B[i]&=~(1<<j); B[j]&=~(1<<i); changed=True
                    elif not a&~eon[z]:
                        edge(F,i,j); changed=True
        if not changed: break
    if smallcomp(F,B): return 'small component (minimum only)'
    N=[m|1<<i for i,m in enumerate(F)]
    if any((full&~(N[a]|N[b])).bit_count()<4 for a,b in combinations(range(n),2)):
        return 'guard pair leaves <4'
    why,rd=kernel(F,B,rr,marked)
    return 'open' if why=='open' else why+' '+str(rd)

def classify(H,rr,d,marked,ledger,prefix=''):
    ab=partial(H,rr,d,marked)
    if ab is None: ledger[prefix+'incompatible']+=1; return False
    F,B=ab
    reason=screen(H,rr,d,marked,F,B)
    if reason=='open':
        reason='3+3: '+screen(H,rr,d,marked,F,B,True)
    ledger[prefix+reason]+=1
    return reason.endswith('open')

def deficits(x,k):
    if k==1: yield (x,); return
    for i in range(x+1):
        for t in deficits(x-i,k-1): yield (i,)+t

R=tuple(x for x in range(1,64) if not p6(add(C,x)))
P=tuple(x for x in R if x.bit_count()==2)
big=tuple(x for x in R if x.bit_count()>2)
sym=[{m:sum(1<<((s*i+b)%6) for i in bits(m)) for m in R}
     for s in (-1,1) for b in range(6)]
geo=[tuple(P.index(g[x]) for x in P) for g in sym]
def extras(start,slack,left):
    yield ()
    if left:
        for i in range(start,len(big)):
            x=big[i]; cost=x.bit_count()-2
            if cost<=slack:
                for t in extras(i,slack-cost,left-1): yield (x,)+t

@lru_cache(maxsize=24000)
def paircounts(deg):
    out=[]
    for a,b,c in product(*(range(1+min(deg[i],deg[i+3])) for i in range(3))):
        x,y,z,u,v,w=(q-r for q,r in zip(deg,(a,b,c,a,b,c)))
        vals=(x+z-v,y+u-w,x+v-z,z+v-x,y+w-u,u+w-y)
        if min(vals)<0 or any(i&1 for i in vals): continue
        p,q,r,s,t,l=(i//2 for i in vals)
        out.append((p,a,q,r,b,s,t,c,l))
    return out

def cycle(n,d,seconds):
    start=monotonic(); slack=6*(d-2)-2*(n-6); heavy=[]
    if slack>=2:
        for u in extras(0,slack-2,n-8):
            t=tuple(sorted((21,42)+u))
            images=[tuple(sorted(g[x] for x in t)) for g in sym]
            if min(images)==t: heavy.append((t,[i for i,z in enumerate(images) if z==t]))
    ledger=Counter(); samples=[]; digest=sha256(); done=0
    for t,stab in heavy:
        if monotonic()-start>seconds: break
        done+=1
        cap=tuple(d-2-sum(m>>i&1 for m in t) for i in range(6))
        left=n-6-len(t); unused=sum(cap)-2*left
        if min(cap)<0 or unused<0: continue
        counts=Counter(t); T=P+tuple(sorted(counts))
        base=np.array([x.bit_count()+sum(v for y,v in counts.items() if option(C,x,y)==2) for x in T])
        mat=np.array([[int(option(C,x,y)==2) for x in T] for y in P])
        for z in deficits(unused,6):
            deg=tuple(a-b for a,b in zip(cap,z))
            if min(deg)<0: continue
            qs=paircounts(deg)
            if not qs: continue
            Q=np.asarray(qs,dtype=np.int16); force=base+Q@mat
            over=((force[:,:9]>d)&(Q>0)).any(axis=1)|(force[:,9:]>d).any(axis=1)
            for j,q in enumerate(qs):
                if any(tuple(q[i] for i in geo[k])<q for k in stab): continue
                if over[j]: ledger['forced degree']+=1; continue
                rr=tuple(m for m,v in zip(P,q) for _ in range(v))+t
                assert len(rr)==n-6
                if classify(C,rr,d,True,ledger): samples.append((t,q))
        digest.update(repr((t,sorted(ledger.items()))).encode())
    print('C6 exact order/cap',n,d,'heavy orbits',done,'/',len(heavy),
          'full multiset orbits',sum(ledger.values()),'ledger',dict(ledger),
          'unresolved',samples[:20],'digest',digest.hexdigest(),'sec',round(monotonic()-start,1),flush=True)

for n,d in ((22,8),(23,8),(24,9)):
    cycle(n,d,105)

# Independent biclique branch. Enumerate *all* induced graphs on the two
# sides up to side isomorphism, then enumerate labeled anchor incidence
# multiplicities. Only excess incidences and unused capacity consume slack.
atlas={}
for g in nx.graph_atlas_g():
    if len(g): atlas.setdefault(len(g),[]).append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))
def join(A,B):
    a,b=len(A),len(B)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in B)
def multi(H,n,d):
    h=len(H); L=n-h
    cap=tuple(d-m.bit_count() for m in H)
    slack=sum(cap)-L
    if min(cap)<0 or slack<0: return
    rows=[m for m in range(1,1<<h) if m.bit_count()>=2 and m.bit_count()-1<=slack
          and m.bit_count()<=d and all(cap[i] for i in bits(m)) and not p6(add(H,m))]
    singles=[not p6(add(H,1<<i)) for i in range(h)]
    def walk(start,cap,left,s,t):
        for z in deficits(s,h):
            q=tuple(a-b for a,b in zip(cap,z))
            if min(q)<0 or any(v and not singles[i] for i,v in enumerate(q)): continue
            assert sum(q)==left
            yield t+tuple(1<<i for i,v in enumerate(q) for _ in range(v))
        if left:
            for j in range(start,len(rows)):
                m=rows[j]; c=m.bit_count()-1
                if c<=s and all(cap[i]>0 for i in bits(m)):
                    yield from walk(j,tuple(v-((m>>i)&1) for i,v in enumerate(cap)),left-1,s-c,t+(m,))
    yield from walk(0,cap,L,slack,())

t0=monotonic()
for n,d in ((24,6),(23,6),(22,6),(24,5),(23,5),(22,5)):
    for a in range(1,d+1):
        for b in range(a,d+1):
            slack0=(d+1)*(a+b)-2*a*b-n
            if not 0<=slack0<=3: continue
            ledger=Counter(); patterns=0; samples=[]; completed=True
            for i,A in enumerate(atlas[a]):
                for j,B in enumerate(atlas[b]):
                    if a==b and i>j: continue
                    H=join(A,B)
                    cap=[d-v.bit_count() for v in H]
                    if min(cap)<0 or sum(cap)<n-a-b or p6(A) or p6(B): continue
                    patterns+=1
                    for rr in multi(H,n,d):
                        if monotonic()-t0>104: completed=False; break
                        if classify(H,rr,d,False,ledger) and len(samples)<2: samples.append((H,rr))
                    if not completed: break
                if not completed: break
            print('biclique',n,d,a,b,'side patterns',patterns,'labeled multisets',sum(ledger.values()),
                  'completed',completed,'ledger',dict(ledger),'open examples',samples,flush=True)
            if not completed: break
        if monotonic()-t0>104: break
    if monotonic()-t0>104: break
```
