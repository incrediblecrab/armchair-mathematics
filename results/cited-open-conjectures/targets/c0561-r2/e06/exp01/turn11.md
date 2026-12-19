```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import time
import numpy as np

# Decide the actual credit violation at small sizes, not just feasibility
# of 16 cheap witnesses. Fix an exceptional S = {1,2,3,4}. Enumerate witness
# columns up to the exact cost budget, then search ALL incomparable extensions.
start = time.monotonic()
stop = start + 267
S, U = 15, 511
F = np.arange(65536, dtype=np.int32)
w = (252,224,189,144,42)  # add 42 for each represented shattered four-set

def subs(x):
    y = x
    while True:
        yield y
        if not y: break
        y = (y-1)&x

sh = np.zeros(65536, dtype=np.uint16)
for s in range(16):
    yes = np.ones(65536,dtype=bool)
    for r in subs(s):
        yes &= (F & sum(1<<i for i in range(16) if i&s==r))!=0
    sh |= yes.astype(np.uint16)<<s
price = np.zeros((5,65536),dtype=np.int32)
for d in range(5):
    for s in range(16):
        if d+s.bit_count()<=4:
            price[d] += ((F>>s)&1)*w[d+s.bit_count()]

words = []
canon = np.ones(65536,dtype=bool)
for pi in permutations(range(4)):
    c=[0]
    for j in pi: c.append(c[-1]|1<<j)
    words.append(sum(((F>>r)&1)<<i for i,r in enumerate(c)).astype(np.uint8))
    fp=np.zeros_like(F)
    for j in range(16):
        r=sum(((j>>i)&1)<<pi[i] for i in range(4))
        fp |= ((F>>j)&1)<<r
    canon &= F<=fp
words = np.array(words)
P=np.array([0,252,1008,1008,1008,1071,1008,1008,252,315,1071,1071,252,315,252,252,
            0,252,1008,1008,1008,1071,1008,1008,0,252,1008,1008,0,252,0,0],dtype=np.int32)
unit=24*price[1,sh[F]&sh[65535^F]]-P[words].sum(0,dtype=np.int32)
mn=int(unit.min())
unit-=mn
C=np.array(list(combinations_with_replacement(range(32),5)),dtype=np.int16)
legal=((C&1)==0).any(1)&((C&16)!=0).any(1)
for i,j in combinations(range(5),2):
    legal &= (((C>>i)&1)&(1^((C>>j)&1))).any(1)
C=C[legal]
v=np.arange(32,dtype=np.int16)
x,y=v[:,None],v[None,:]
joint=(189*((x&y!=0)&(x&(31^y)!=0)&((31^x)&y!=0)&((x|y)!=31))).astype(np.int16)
cc=P[C].sum(1,dtype=np.int32)
for i,j in combinations(range(5),2):
    cc+=joint[C[:,i],C[:,j]]
cm=int(cc.min())
floor24=24*(int(price[0,sh[65535]])+cm)+5*mn
assert floor24==24*5280
tab=[None]*6
tab[5]=np.full(32**5,30000,dtype=np.int16)
assert cc.max()-cm<30000
for pi in permutations(range(5)):
    ix=C[:,pi[0]].astype(np.int32)
    for j in pi[1:]: ix=(ix<<5)|C[:,j]
    tab[5][ix]=cc-cm
for d in range(4,-1,-1):
    tab[d]=tab[d+1].reshape(-1,32).min(1)

rels=[(r,s) for r in range(16) for s in range(16) if r!=s and r&s==r]
cb=np.array([((F>>r)&1) & (1^((F>>s)&1)) for r,s in rels]
            +[1^(F&1),(F>>15)&1],dtype=bool)
def corr(f,ids):
    z=sh[f&ids]&sh[f&(65535^ids)]&sh[(65535^f)&ids]&sh[65535^(f|ids)]
    return 24*price[2,z]-joint[words[:,f,None],words[:,ids]].sum(0,dtype=np.int32)

# One 16-bit lane per probe; fill unused trace bits with ones. Intersect
# adjacent halves four times to identify exactly the completely covered lanes.
probes=[s for s in range(512) if s.bit_count()<=4]
ev=[0]*512
pad=0
rk=[0]*5
pos={}
for j,s in enumerate(probes):
    k=s.bit_count()
    ix={r:i for i,r in enumerate(subs(s))}
    rk[k]|=1<<(16*j)
    pos[s]=1<<(16*j)
    pad|=(65536-(1<<(1<<k)))<<(16*j)
    for x in range(512):
        ev[x]|=1<<(16*j+ix[x&s])
rep=[pos[x] if x.bit_count()==4 else pos[U^x] if x.bit_count()==5 else 0
     for x in range(512)]
def phicost(hit,represented):
    z=hit
    for j in (8,4,2,1): z &= z>>j
    return (sum(c*(z&m).bit_count() for c,m in zip(w,rk))
            +42*(z&represented).bit_count())

inc=[sum(1<<y for y in range(512) if x&y not in (x,y)) for x in range(512)]
univ=((1<<512)-1) ^ (1<<S) ^ (1<<(U^S))
class Deadline(Exception): pass
class Found(Exception): pass

def decide(m):
    cap=252*m-1
    stats=Counter()
    cache=set()
    def clock():
        if time.monotonic()>stop: raise Deadline
    def extend(B,domain,hit,represented):
        stats['extension nodes']+=1
        if stats['extension nodes']%128==0: clock()
        left=m-len(B)
        if not left:
            bs=set(B)
            assert all(x==y or x&y not in (x,y) for x in B for y in B)
            H=[s for s in probes if len({s&x for x in B})==1<<s.bit_count()]
            h=[sum(s.bit_count()==k for s in H) for k in range(5)]
            t=sum(s.bit_count()==4 and s not in bs and (U^s) not in bs for s in H)
            val=sum(c*n for c,n in zip((252,224,189,144,84),h))-252*m-42*t
            assert S in H and S not in bs and (U^S) not in bs
            assert val==phicost(hit,represented)-252*m and val<0
            print("COUNTEREXAMPLE TO CREDIT: masks,size,h,t,252D-42t:",
                  sorted(B),m,h,t,val,flush=True)
            raise Found
        if domain.bit_count()<left: return
        ok=0
        while domain:
            b=domain&-domain
            domain^=b
            x=b.bit_length()-1
            if phicost(hit|ev[x],represented|rep[x])<=cap: ok|=b
        while ok.bit_count()>=left:
            b=ok&-ok
            ok^=b
            x=b.bit_length()-1
            extend(B+(x,),ok&inc[x],hit|ev[x],represented|rep[x])
    def complete(cs):
        key=tuple(sorted(cs))
        if key in cache: return
        if len(cache)>200000: cache.clear()
        cache.add(key)
        stats['complete column multisets tested']+=1
        B=tuple(r|(sum(((f>>r)&1)<<i for i,f in enumerate(key))<<4) for r in range(16))
        hit,represented,domain=pad,0,univ
        for x in B:
            hit|=ev[x]; represented|=rep[x]; domain&=inc[x]
        if phicost(hit,represented)>cap: return
        stats['witnesses within full cost cap']+=1
        extend(B,domain,hit,represented)
    def dfs(X,ids,unc,prefix,spent,extra):
        stats['column nodes']+=1
        if stats['column nodes']%32==1: clock()
        d=len(X)
        room=24*cap-floor24-spent
        keep=extra<=room
        ids,extra=ids[keep],extra[keep]
        if not len(ids): return
        ds=tab[d+1][(prefix[:,None]<<5)|words[:,ids]]
        keep=(ds.max(0)<30000)&(ds.sum(0,dtype=np.int32)+extra<=room)
        ids,extra=ids[keep],extra[keep]
        if not len(ids): return
        if d==0:
            pick=np.flatnonzero(cb[rels.index((0,15)),ids]&canon[ids])
        elif len(unc):
            cnt=cb[np.ix_(unc,ids)].sum(1)
            if not cnt.min(): return
            pick=np.flatnonzero(cb[unc[cnt.argmin()],ids])
        else:
            pick=range(len(ids))
        live=np.ones(len(ids),dtype=bool)
        for jj,j in enumerate(pick):
            if jj%128==0: clock()
            f=int(ids[j])
            nc=unc[~cb[unc,f]]
            if d==4:
                if not len(nc): complete(X+(f,))
            else:
                # A column function may occur more than once. Keep the
                # current choice available for later fillers even after it
                # has discharged all clauses that it can satisfy.
                nxt=ids[live]
                ne=extra[live]+corr(f,nxt)
                dfs(X+(f,),nxt,nc,(prefix<<5)|words[:,f],spent+int(extra[j]),ne)
            live[j]=False
    ids=F[unit<=24*cap-floor24]
    try:
        dfs((),ids,np.arange(len(cb)),np.zeros(24,dtype=np.int32),0,unit[ids])
    except Deadline: return "UNKNOWN",stats
    except Found: return "SAT",stats
    return "EXHAUSTED",stats

for m in range(22,33):
    ans,stats=decide(m)
    print("unrestricted size, violation decision, exact search counts:",m,ans,dict(stats),
          "elapsed seconds:",round(time.monotonic()-start,1),flush=True)
    if ans!="EXHAUSTED": break
```
