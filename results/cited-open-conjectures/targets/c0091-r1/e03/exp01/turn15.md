```python
import itertools as I, time
from collections import Counter
import numpy as np
from pysat.solvers import Glucose4

t0=time.monotonic()
K=range(4)
S=list(I.permutations(K,2))
idx={s:i for i,s in enumerate(S)}
pairs=list(I.combinations(range(5),2))
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
PAT=sorted((p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))
            and tuple(dict.fromkeys(p))==tuple(range(len(set(p))))),key=lambda p:(-len(set(p)),p))
assert len(O)==12 and len(PAT)==10
pw=np.array([12**j for j in range(5)],dtype=np.int32)
raw=np.arange(12**5,dtype=np.int32)
digits=(raw[:,None]//pw%12).astype(np.int8)
canon=raw.copy()
for f in I.permutations(K):
    r=np.array([idx[f[a],f[b]] for a,b in S],dtype=np.int32)
    canon=np.minimum(canon,r[digits]@pw)
rep,lookup=np.unique(canon,return_inverse=True)
N=len(rep); D=digits[rep]
own,forbid=np.array(S,dtype=np.int8)[D].transpose(2,0,1)
assert N==10376

# Delay the exterior colour until we actually attach its vertex. Each
# terminal is summarized exactly by (own colour, other forbidden colour):
# of the three proper colours for its eventual neighbour, exactly two work.
def missing(c,a,b):
    if a==b: return a
    assert len({c,a,b})==3
    return 6-c-a-b
top=np.zeros(N+1,dtype=bool)
bot=np.zeros((12,N+1),dtype=bool)
for p in I.product(K,repeat=5):
    if any(p[i]==p[i-1] for i in range(5)): continue
    f=tuple(missing(p[i],p[i-1],p[(i+1)%5]) for i in range(5))
    # Top colours p must satisfy the bottom terminal's list, while the
    # last bottom colours must satisfy the top pentagon's own lists.
    top[:N]|=((p!=own)&(p!=forbid)&(own!=f)).all(axis=1)
    for h,o in enumerate(O):
        q=sum(int(pw[j])*idx[p[i],f[i]] for i,j in enumerate(o))
        bot[h,lookup[q]]=True
assert all(bot.sum(axis=1)==10)
print('list-cut orbits',N,'top accepts',int(top.sum()),'bottom seeds/order',int(bot[0].sum()),flush=True)

ids=np.array([[idx.get((a,b),-1) for b in K] for a in K],dtype=np.int16)
allowed=np.array([[c for c in K if c not in t] for t in S],dtype=np.int16)
moves=[]
for i,j in pairs:
    base=rep-D[:,i].astype(np.int32)*pw[i]-D[:,j].astype(np.int32)*pw[j]
    J=np.full((4,N+1),N,dtype=np.int16)
    for h,(r,s) in enumerate(I.product(range(2),repeat=2)):
        a=allowed[D[:,i],r]; b=allowed[D[:,j],s]
        good=a!=b
        x=own[good,i]; y=own[good,j]; a=a[good]; b=b[good]
        fa=np.where(x==b,x,6-a-x-b)
        fb=np.where(y==a,y,6-b-y-a)
        ai=ids[a,fa]; bj=ids[b,fb]
        assert ai.min()>=0 and bj.min()>=0
        J[h,np.flatnonzero(good)]=lookup[base[good]+pw[i]*ai+pw[j]*bj]
    assert np.min(np.count_nonzero(J[:,:N]!=N,axis=0))>=2
    moves.append(J)
def pre(v,m):
    return v[m[0]]|v[m[1]]|v[m[2]]|v[m[3]]

def direct(o,path):
    A=[[] for _ in range(5)]
    def join(v,w): A[v].append(w); A[w].append(v)
    for i,j in enumerate(o): join(j,o[i-1])
    ports=list(range(5))
    for h in path:
        i,j=pairs[h]; a=len(A); b=a+1; A.extend([[],[]])
        join(ports[i],a); join(ports[j],b); join(a,b)
        ports[i],ports[j]=a,b
    n=len(A); A.extend([[] for _ in range(5)])
    for i in range(5): join(n+i,n+(i+1)%5); join(n+i,ports[i])
    assert all(len(set(r))==len(r)==3 and v not in r for v,r in enumerate(A))
    def solve(k):
        F=[]
        for v,row in enumerate(A):
            X=[1+k*v+a for a in range(k)]
            F.append(X); F.extend([-a,-b] for a,b in I.combinations(X,2))
            for w in row:
                if w>v: F.extend([-a,-(a+k*(w-v))] for a in X)
            B=[1+k*w for w in row]
            for p in list(I.permutations(range(k),3))+[(c,c,c) for c in range(k)]:
                F.append([-a-c for a,c in zip(B,p)])
        with Glucose4(bootstrap_with=F) as s:
            pats=[tuple(range(5))] if k==5 else PAT
            for p in pats:
                if not s.solve(assumptions=[1+k*(n+i)+a for i,a in enumerate(p)]): continue
                m=s.get_model()
                c=[next(a for a in range(k) if m[k*v+a]>0) for v in range(len(A))]
                assert all(c[v] not in {c[w] for w in row} and len({c[w] for w in row})==2
                           for v,row in enumerate(A))
                return True
            return False
    return solve(5),solve(4)
controls=Counter()
for word in [(),(0,),(1,8),(3,2,6),(5,1,9,0),(0,0,0,0,0)]:
    A=top
    for h in reversed(word): A=pre(A,moves[h])
    for h,o in enumerate(O):
        rb,four=direct(o,word)
        assert four==bool((bot[h]&A).any())
        controls[rb,four]+=1
print('direct full-colouring SAT controls (rainbow,four)',dict(controls),flush=True)

F=[tuple((a+s*j)%5 for j in range(5)) for s in (1,-1) for a in range(5)]
acts=np.array([[pairs.index(tuple(sorted((f[i],f[j])))) for i,j in pairs] for f in F],dtype=np.int16)
gs=np.array([np.append(lookup[D[:,np.argsort(f)].astype(np.int32)@pw],N) for f in F],dtype=np.int16)
assert all(np.array_equal(top[g],top) for g in gs)
J=[[g[m] for g in gs] for m in moves]
def code(w):
    z=0
    for d in w: z=z*10+d
    return z
def level(L):
    n=10**L
    ix=np.full(n,-1,dtype=np.int32); mp=np.zeros(n,dtype=np.int8); ws=[]
    inv=[F.index(tuple(np.argsort(f))) for f in F]
    for z in range(n):
        if ix[z]>=0: continue
        w=tuple(z//10**j%10 for j in range(L-1,-1,-1)); q=len(ws); ws.append(w)
        for t in range(10):
            a=code(acts[t,d] for d in w)
            ix[a]=q; mp[a]=inv[t]
    return ws,ix,mp
def margin(a):
    return int(np.count_nonzero(bot&a,axis=1).min())
def failbottom(a):
    h=np.flatnonzero(~(bot&a).any(axis=1))
    return None if not len(h) else O[int(h[0])]

# Lookahead zero: find a single set allowing immediate closure and
# indefinite continuation against ANY next rung, chosen after the cut.
W=top.copy(); cert=False
for it in range(1,N+2):
    nxt=W.copy()
    for m in moves: nxt&=pre(W,m)
    print('zero-lookahead pass',it,'remaining',int(nxt.sum()),'minimum bottom overlap',margin(nxt),flush=True)
    if not margin(nxt): break
    if np.array_equal(nxt,W):
        assert all(not (W&~pre(W,m)).any() for m in moves) and not (W&~top).any()
        print('ALL LENGTHS unconditional four-colour certificate at zero lookahead',flush=True)
        cert=True; break
    W=nxt

previx=np.zeros(1,dtype=np.int32); prevmp=np.zeros(1,dtype=np.int8); prevbase=np.array([top])
short=margin(top)>0
for L in range(1,6):
    if cert: break
    ws,ix,mp=level(L)
    base=np.empty((len(ws),N+1),dtype=bool); arcs=[]
    for q,w in enumerate(ws):
        t=code(w[1:])
        base[q]=pre(prevbase[previx[t]],J[w[0]][prevmp[t]])
        arcs.append([(int(ix[10*t+d]),int(mp[10*t+d])) for d in range(10)])
    short=short and all(margin(row)>0 for row in base)
    print('lookahead',L,'windows',len(ws),'every short word closes?',short,'seconds',round(time.monotonic()-t0,1),flush=True)
    assert short
    W=base.copy(); abort=False
    for it in range(1,1001):
        changed=0; bad=None
        for q,w in enumerate(ws):
            t=W[q].copy()
            for r,f in arcs[q]: t&=pre(W[r],J[w[0]][f])
            lost=int(np.count_nonzero(W[q]^t))
            if lost:
                W[q]=t; changed+=lost
                bad=failbottom(t)
                if bad: break
            if q%128==0 and time.monotonic()-t0>235:
                abort=True; break
        if bad:
            print('no strategy; window, missed bottom',tuple(pairs[d] for d in w),bad,'pass',it,flush=True)
            break
        if abort: break
        if it<=4 or changed==0: print('pass',it,'deletions',changed,flush=True)
        if not changed:
            for q,w in enumerate(ws):
                assert not (W[q]&~base[q]).any()
                for r,f in arcs[q]:
                    assert not (W[q]&~pre(W[r][gs[f]],moves[w[0]])).any()
            low=min(margin(row) for row in W)
            assert low>0
            print('ALL LENGTHS unconditional four-colour certificate; lookahead',L,'inclusions',10*len(ws),
                  'minimum bottom overlap',low,'winning set sizes',sorted(Counter(map(int,W.sum(axis=1))).items()),flush=True)
            cert=True; break
    if abort: print('time cutoff; no fixed-point claim',flush=True); break
    previx,prevmp,prevbase=ix,mp,base
    del W
print('seconds',round(time.monotonic()-t0,1),flush=True)
```
