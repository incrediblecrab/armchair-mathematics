```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def paths(A,k):
    def go(v,rest,p):
        if len(p)==k:
            if p[0]<p[-1]: yield p
            return
        tail=rest&~A[v]&~(1<<v)
        for w in bits(rest&A[v]): yield from go(w,tail,p+(w,))
    full=(1<<len(A))-1
    for i in range(len(A)): yield from go(i,full^(1<<i),(i,))

def p6(A):
    return next(paths(A,6),None) is not None

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
P=(5,9,10,17,18,20,34,36,40)
@lru_cache(None)
def options(H,x,y):
    return sum(1<<e for e in (0,1) if not p6(add(add(H,x),y|(e<<len(H)))))

# Unit propagation on ALL ordered induced six-path constraints. A path
# with one undecided incidence forces the opposite incidence. Record its
# actual six vertices, so each unit or contradiction is replayable.
def units(F,B):
    full=(1<<len(F))-1
    def go(p,used,lit):
        v=p[-1]
        earlier=used^(1<<v)
        if len(p)==6:
            if p[0]<v: yield (lit,p)
            return
        choices=B[v]&full&~used
        while choices:
            b=choices&-choices; choices-=b; w=b.bit_length()-1
            if F[w]&earlier: continue
            chords=B[w]&earlier
            need_edge=not (F[v]&b)
            if int(need_edge)+chords.bit_count()>int(lit is None): continue
            q=lit
            if need_edge: q=(min(v,w),max(v,w),0)
            elif chords:
                z=chords.bit_length()-1; q=(min(z,w),max(z,w),1)
            yield from go(p+(w,),used|b,q)
    for i in range(len(F)): yield from go((i,),1<<i,None)

def apply(F,B,i,j,e):
    if e: edge(F,i,j)
    else: B[i]&=~(1<<j); B[j]&=~(1<<i)

def propagate(F,B,d,log):
    while True:
        changed=False
        for i in range(len(F)):
            if F[i].bit_count()>d:
                log.append(('degree contradiction',i,F[i]))
                return False
            if F[i].bit_count()==d and B[i]!=F[i]:
                z=B[i]^F[i]; log.append(('degree units',i,z))
                for j in bits(z): apply(F,B,i,j,0)
                changed=True
        forced={}
        for q,p in units(F,B):
            if q is None:
                log.append(('forced P6',p))
                return False
            i,j,e=q
            if (i,j,1-e) in forced:
                log.append(('conflicting P6 units',q,p,forced[i,j,1-e]))
                return False
            forced.setdefault(q,p)
        for (i,j,e),p in forced.items():
            apply(F,B,i,j,e)
            log.append(('P6 unit',i,j,e,p))
            changed=True
        if not changed: return True

def fixedgame(F,B,rr,marked):
    n=len(F); full=(1<<n)-1
    safe=np.array([full&~(m|1<<i) for i,m in enumerate(F)],dtype=np.uint32)
    S=safe[:,None,None]&safe[None,:,None]&safe[None,None,:]
    req=[]
    if marked:
        for c,m in (((0,2,4),42),((1,3,5),21)):
            ok=sum(1<<(6+i) for i,v in enumerate(rr) if v==m)
            for t in permutations(c): S[t]&=np.uint32(ok)
            req.append((c,1<<(6+rr.index(m))))
    M=[list(bits(m|1<<i)) for i,m in enumerate(F)]
    tabs=[]
    for base in range(0,n,8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|((B[i]|1<<i) if i<n else 0)
        tabs.append(np.array(t,dtype=np.uint32))
    rd=0
    while S.all() and all(int(S[t])&m for t,m in req):
        U=tabs[0][S&255]
        for j,t in enumerate(tabs[1:],1): U|=t[(S>>(8*j))&255]
        for j in range(3):
            X=U.swapaxes(0,j)
            U=np.stack([np.bitwise_and.reduce(X[ds],axis=0) for ds in M]).swapaxes(0,j)
        T=S&U
        if np.array_equal(T,S): return False,rd,S
        S=T; rd+=1
    return True,rd,S

def solve_last(t,q):
    rr=tuple(m for m,v in zip(P,q) for _ in range(v))+t
    A=C
    for m in rr: A=add(A,m)
    F=list(A); B=list(A)
    for i,j in combinations(range(len(rr)),2):
        o=options(C,rr[i],rr[j])
        if o==2: edge(F,i+6,j+6)
        if o&2: edge(B,i+6,j+6)
    i,j=6+rr.index(21),6+rr.index(42)
    assert B[i]>>j&1
    edge(F,i,j)
    ledger=Counter(); digest=sha256(); start=monotonic(); survivors=[]
    def visit(F,B,decisions):
        if monotonic()-start>35:
            ledger['budget frontier']+=1
            return
        log=[]
        if not propagate(F,B,9,log):
            reason=log[-1][0]
        else:
            win,rd,S=fixedgame(F,B,rr,True)
            if win: reason='switch win '+str(rd)
            elif F==B:
                assert not p6(F)
                win0,rd0,K=fixedgame(F,F,rr,False)
                reason='exact win' if win0 else 'exact evasion'
                if not win0:
                    triples=combinations_with_replacement(range(len(F)),3)
                    survivors.append((F[:],sum(int(K[c]).bit_count() for c in triples)))
            else:
                i,j=max(((i,j) for i in range(len(F)) for j in bits(B[i]&~F[i]) if j>i),
                        key=lambda e:(sum(F[v].bit_count() for v in e),
                                      -sum((F[v]^B[v]).bit_count() for v in e)))
                for val in (0,1):
                    ff,bb=F[:],B[:]; apply(ff,bb,i,j,val)
                    visit(ff,bb,decisions+((i,j,val),))
                reason='split'
        ledger[reason]+=1
        digest.update(repr((decisions,log,reason)).encode())
        if not decisions:
            print("root certificate",t,q,"log entries",len(log),"first",log[:2],"last",log[-2:],flush=True)
    visit(F,B,())
    print("order 24 cap 9 residual",t,q,"ledger",dict(ledger),"digest",digest.hexdigest(),
          "certified counterexamples",survivors,"seconds",round(monotonic()-start,2),flush=True)

for t,q in [((7,21,42,61),(1,2,1,1,3,1,1,2,2)),
            ((21,42,63),(1,2,2,2,2,1,1,3,1)),
            ((21,42,63),(1,3,1,1,3,1,1,3,1))]:
    solve_last(t,q)

# Marked-witness search, independent of enumerating multiplicities.
# Each obligation records an actual cops-to-move state in the evasion
# relation. If moving the cops forces a previously unmarked reply, add
# that very vertex, branching on its full neighborhood in the marks.
def pairs(k): return tuple(combinations(range(k),2))
bad5={}; bad4={}
for t in permutations(range(6)):
    es={tuple(sorted(e)) for e in zip(t,t[1:])}
    for k in (4,5):
        f=sum(1<<j for j,e in enumerate(pairs(k)) if e in es)
        x=sum(1<<i for i in range(k) if (i,k) in es)
        if k==5: bad5[f]=bad5.get(f,0)|1<<x
        elif (4,5) in es:
            y=sum(1<<i for i in range(4) if (i,5) in es)
            bad4.setdefault(f,[0]*16)[x]|=1<<y

@lru_cache(maxsize=2048)
def projection(h,I):
    a=np.arange(1<<h,dtype=np.int32); z=np.zeros_like(a)
    for j,i in enumerate(I): z|=((a>>i)&1)<<j
    return z.astype(np.uint8)

def code(H,I):
    return sum(1<<j for j,(a,b) in enumerate(pairs(len(I))) if H[I[a]]>>I[b]&1)

def bigint(bools):
    return int.from_bytes(np.packbits(bools,bitorder='little').tobytes(),'little')

@lru_cache(maxsize=8)
def moves(H):
    T=tuple(combinations_with_replacement(range(len(H)),3)); ix={c:i for i,c in enumerate(T)}
    near=[list(bits(m|1<<i)) for i,m in enumerate(H)]
    M=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(near[v] for v in c))})) for c in T]
    return T,ix,M

def arena(H,h0,n,d,cost,req,cycle,private):
    h=len(H); mask=(1<<h0)-1; known=(1<<h)-1
    cap=[d-v.bit_count() for v in H]
    if min(cap)<0 or h>n: return 'capacity',()
    slack=sum(cap[:h0])-cost*(n-h) if n<1000 else 10**6
    if slack<0: return 'slack',()
    forbidden=np.zeros(1<<h,dtype=bool)
    for I in combinations(range(h),5):
        f=bad5.get(code(H,I))
        if f: forbidden|=np.array([bool(f>>i&1) for i in range(32)])[projection(h,I)]
    tight=sum(1<<i for i,c in enumerate(cap) if c==0)
    rr=[m for m in range(1,1<<h) if h<n and not forbidden[m] and m&mask and
        not m&tight and m.bit_count()<=d and (m&mask).bit_count()-cost<=slack]
    if h<n and not rr: return 'no trace for remaining vertices',()
    r=h+len(rr); full=(1<<r)-1
    N=[m|1<<i for i,m in enumerate(H)]+[m|1<<(h+i) for i,m in enumerate(rr)]
    cols=[sum(1<<(h+j) for j,m in enumerate(rr) if m>>i&1) for i in range(h)]
    for i in range(h): N[i]|=cols[i]
    if h+2<=n and rr:
        pre=np.array(rr,dtype=np.int32); dis=[0]*len(rr)
        for I in combinations(range(h),4):
            bad=bad4.get(code(H,I))
            if bad is None: continue
            z=projection(h,I)[pre]
            groups=[bigint(z==j) for j in range(16)]
            invalid=[sum(groups[y] for y in bits(x)) for x in bad]
            for j,label in enumerate(z.tolist()): dis[j]|=invalid[label]
        extras=[(m&mask).bit_count()-cost for m in rr]
        noex={e:sum(1<<j for j,x in enumerate(extras) if e+x>slack) for e in set(extras)}
        near=sum(1<<i for i,c in enumerate(cap) if c==1)
        sat=sum(1<<j for j,m in enumerate(rr) if m.bit_count()==d)
        for j,m in enumerate(rr):
            if m.bit_count()==d: continue
            ban=dis[j]|noex[extras[j]]|sat
            for i in bits(m&near): ban|=cols[i]>>h
            N[h+j]|=(full&~known)&~(ban<<h)
    T,ix,M=moves(H)
    S=[full&~(N[a]|N[b]|N[c]) for a,b,c in T]
    if cycle:
        for c,m in (((0,2,4),42),((1,3,5),21)):
            indices=[i for i in range(6,h) if H[i]&63==m]
            indices.extend(h+j for j,x in enumerate(rr) if x&63==m)
            S[ix[c]]&=sum(1<<i for i in indices)
    reqi=[(ix[c],v) for c,v in req]
    while True:
        if not all(S): return 'initial triple wins',()
        if any(not S[i]>>v&1 for i,v in reqi): return 'specified state wins',()
        images={}
        for s in set(S):
            z=0
            for j in bits(s): z|=N[j]
            images[s]=z
        U=[images[s] for s in S]; new=[]
        for s,ds in zip(S,M):
            for j in ds:
                s&=U[j]
                if not s: break
            new.append(s)
        if S==new: break
        S=new
    choices=[]
    def consider(v,c,tag):
        if not v&known:
            choices.append((v.bit_count(),tag,c,v))
    for k,v in reqi:
        for j in M[k]: consider(S[j]&N[v],T[j],0)
    for j,c in enumerate(T): consider(S[j],c,1)
    # Private singleton traces are compulsory only when the chosen
    # dominating biclique is inclusion-minimal and its side remains nonempty.
    for i in private:
        if any((H[j]&mask)==1<<i for j in range(h0,h)): continue
        v=sum(1<<(h+j) for j,x in enumerate(rr) if x&mask==1<<i)
        consider(v,(),2)
    if not choices: return 'open marked relaxation',()
    cnt,tag,c,v=min(choices)
    return ('branch',tag,c),tuple(rr[j-h] for j in bits(v))

def search(H,h0,n,d,cost,req,cycle,private,maxh,seconds,name):
    start=monotonic(); stats=Counter(); ex={}; dig=sha256()
    def dfs(H,req,seq):
        if monotonic()-start>=seconds:
            stats['budget frontier']+=1; return
        why,choices=arena(H,h0,n,d,cost,req,cycle,private)
        if len(seq)<=1:
            print(name,"prefix",seq,"result",why,"choices",len(choices),choices[:24],flush=True)
        dig.update(repr((seq,why,choices)).encode())
        if type(why) is str:
            stats[why]+=1; ex.setdefault(why,seq); return
        if len(H)>=maxh:
            stats['depth frontier']+=1; ex.setdefault('depth frontier',(seq,why,choices)); return
        _,tag,c=why
        for m in choices:
            newreq=req+((c,len(H)),) if tag!=2 else req
            dfs(add(H,m),newreq,seq+(m,))
        stats['branches']+=1
    dfs(H,req,())
    print(name,"ledger",dict(stats),"first surviving prefix",ex.get('open marked relaxation',ex.get('depth frontier')),
          "digest",dig.hexdigest(),"seconds",round(monotonic()-start,2),flush=True)

H=add(add(C,42),21|64)
req=(((0,2,4),6),((1,3,5),7))
for n,d,secs in ((24,13,38),(24,10,28),(10000,10000,15)):
    search(H,6,n,d,2,req,True,(),11,secs,('C6 with linked witnesses',n,d))

def bic(a,b):
    return tuple([((1<<b)-1)<<a]*a+[(1<<a)-1]*b)
for a,b,n,d,depth,secs in ((2,4,24,6,9,12),(3,5,24,6,10,12),(1,4,24,6,9,12),
                           (2,3,23,6,9,8),(1,3,22,6,9,8)):
    private=tuple(range(0 if a>1 else a,a+b))
    search(bic(a,b),a+b,n,d,1,(),False,private,depth,secs,('independent minimal biclique, empty sides internally',n,d,a,b))
```
