```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import time

# Exact dense-root feasibility. For fixed outsider masks X and rank-five
# domain G, upper-bound the cost lost by b deletions using a conditional
# charging certificate. This avoids enumerating large families of deletion
# unions. Enumerate the complement of an outsider family on its support
# when that representation is smaller, including the balanced star case.
start=time.monotonic()
end=start+266
U=511
layers=[[x for x in range(512) if x.bit_count()==k] for k in range(10)]
five=layers[5]; probes=sum(layers[:5],[])
idx={x:i for i,x in enumerate(five)}
ALL=(1<<126)-1
w=(252,224,189,144,42)
def bits(z):
    while z:
        a=z&-z
        yield a
        z^=a
def comp(x,y): return x&y in (x,y)
cone=[sum(1<<j for j,y in enumerate(five) if comp(x,y)) for x in range(512)]
events=[]
for s in probes:
    g=defaultdict(int)
    for j,x in enumerate(five): g[x&s]|=1<<j
    assert len(g)==1<<s.bit_count()
    events.append(tuple(g.items()))
ks=[s.bit_count() for s in probes]
cbits=[(1<<idx[U^s]) if s.bit_count()==4 else 0 for s in probes]

def direct(B):
    bs=set(B)
    assert len(bs)==len(B) and not any(x!=y and comp(x,y) for x in B for y in B)
    H=[s for s in probes if len({s&x for x in B})==1<<s.bit_count()]
    h=[sum(s.bit_count()==k for s in H) for k in range(5)]
    t=sum(s.bit_count()==4 and s not in bs and (U^s) not in bs for s in H)
    return sum(c*n for c,n in zip((252,224,189,144,84),h))-252*len(B)-42*t,h,t

K=[]
for k in range(10):
    sh=set(); v=[0]
    for x in layers[k]:
        sh.update(x^b for b in bits(x))
        v.append(len(sh))
    K.append(v)
def profiles(last,ncap,loss):
    out=[]
    def walk(k,u,n,p):
        if k>last: out.append((p,u-n)); return
        for a in range(min(ncap-n,len(layers[k])-u)+1):
            t=K[9-k][u+a]
            if t-n-a<=loss: walk(k+1,t,n+a,p+(k,)*a)
    walk(0,0,0,())
    return out
def supports(r,cut):
    if not r: return [0]
    return [v for v in range(5,10) if r<=comb(v,5) and
            any(K[4][d]+max(d,K[5][r-d])<=cut for d in
                range(max(1,r-comb(v-1,5)),min(5*r//v,comb(v-1,4))+1))]

@lru_cache(maxsize=2048)
def orders(words):
    if not words: return ((),)
    return tuple((v,)+z for j,v in enumerate(words) if not j or v!=words[j-1]
                 for z in orders(words[:j]+words[j+1:]))
def canon(X,v):
    if not X: return ()
    cols=[sum(1<<i for i,x in enumerate(X) if x>>j&1) for j in range(9)]
    parts=[p for p in (list(range(v)),list(range(v,9))) if p]
    while True:
        rowcolors=[tuple(sum((x>>j)&1 for j in p) for p in parts) for x in X]
        new=[]
        for p in parts:
            split=defaultdict(list)
            for j in p:
                split[tuple(sorted(rowcolors[i] for i,x in enumerate(X) if x>>j&1))].append(j)
            new.extend(split[s] for s in sorted(split))
        if len(new)==len(parts): break
        parts=new
    best=None
    for blocks in product(*(orders(tuple(sorted(cols[j] for j in p))) for p in parts)):
        vals=tuple(sorted(sum(((c>>i)&1)<<j for j,c in enumerate(sum(blocks,())))
                          for i in range(len(X))))
        if best is None or vals<best: best=vals
    return best

def loss_events(X,free,b):
    # All costs are monotone in the selected members. At the full
    # available layer, a lost probe must lose a whole trace class.
    # A represented four can also lose just its 42-point refund.
    gain=0; losses=Counter()
    for s,k,rb,E in zip(probes,ks,cbits,events):
        hit={x&s for x in X}
        zs={a&free for t,a in E if t not in hit}
        if 0 in zs: continue
        rep=k==4 and (s in X or bool(rb&free))
        val=w[k]+42*rep
        gain+=val
        for z in zs:
            if z.bit_count()<=b: losses[z]+=val
        if rep and s not in X and rb not in zs and b: losses[rb]+=42
    return gain,losses

def charge(events,b,depth):
    # Upper bound max_{|H|<=b} sum_{Z subset H} value[Z].
    # A contained event distributes its entire weight across its
    # vertices. Given vertex x in H, the other b-1 positions must
    # accommodate Z-x; recurse. Round every division UP, never down.
    if not events or not b: return 0
    singleton=Counter(); children=defaultdict(Counter)
    if depth==1:
        for z,c in events.items():
            n=z.bit_count()
            a=(c+n-1)//n
            for x in bits(z): singleton[x]+=a
        return sum(sorted(singleton.values(),reverse=True)[:b])
    for z,c in events.items():
        n=z.bit_count()
        if n==1: singleton[z]+=c; continue
        a=(c+n-1)//n
        for x in bits(z): children[x][z^x]+=a
    for x,sub in children.items(): singleton[x]+=charge(sub,b-1,depth-1)
    return sum(sorted(singleton.values(),reverse=True)[:b])

class Timed(Exception): pass
class Found(Exception): pass
def clock():
    if time.monotonic()>end: raise Timed

def verify(m,X,blocked,stats):
    stats['outsider orbits']+=1
    free=ALL^blocked; b=free.bit_count()+len(X)-m
    if b<0: return
    gain,loss=loss_events(X,free,b)
    # A fixed-point scale keeps recursive integer roundoff negligible.
    sc=120; loss={z:sc*c for z,c in loss.items()}
    for depth in (1,2,3):
        if gain*sc-charge(loss,b,depth)>=252*m*sc:
            stats['charge depth '+str(depth)]+=1
            return
    # Branch on deleting versus keeping a five. Include only deletions
    # in the specified size budget, and reprice from scratch after each
    # branch if needed. The bound also applies to forced-kept masks:
    # any loss event containing one of those masks is impossible.
    def branch(free,b,kept):
        stats['deletion nodes']+=1
        if stats['deletion nodes']%64==1: clock()
        domain=free&~kept
        if domain.bit_count()<b: return
        if not b or domain.bit_count()==b:
            G=free if not b else kept
            B=X+tuple(five[u.bit_length()-1] for u in bits(G))
            v,h,t=direct(B)
            if v<0:
                print("CREDIT COUNTEREXAMPLE:",sorted(B),m,h,t,v,flush=True)
                raise Found
            return
        gain,loss=loss_events(X,free,b)
        es={z:c*sc for z,c in loss.items() if not(z&kept)}
        if not es or gain*sc-charge(es,b,2)>=252*m*sc: return
        deg=Counter()
        for z,c in es.items():
            for a in bits(z): deg[a]+=c//z.bit_count()
        a=max(deg,key=deg.get)
        branch(free^a,b-1,kept)
        branch(free,b,kept|a)
    branch(free,b,0)

def run(m,shape,v,stats):
    r=shape.count(4); e=len(shape); tar=126-m+e
    sup=(1<<v)-1
    pool=[x for x in layers[4] if not ((U^x)&~sup)]
    rest=tuple(k for k in shape if k!=4)
    # The previously enumerated uniform-deficit table certifies these
    # dense sizes with <=3 outsiders, or 4 at total sizes 63..113.
    if e<=3 or (e==4 and 63<=m<=113):
        stats['uniform-margin subcases']+=1
        return
    rev=r>len(pool)//2
    nr=len(pool)-r if rev else r
    seen=[set() for _ in range(nr+len(rest)+1)]
    def walk(A,d,X,blocked):
        stats['prefixes']+=1
        if stats['prefixes']%128==1: clock()
        if blocked.bit_count()>tar: return
        key=canon(A,v)
        if key in seen[d]: return
        seen[d].add(key)
        if d<nr:
            candidates=[x for x in pool if x not in A and
                        (rev or (blocked|cone[x]).bit_count()<=tar)]
            need=nr-d
            if len(candidates)<need: return
            if not rev:
                # Any two distinct fours have at most one common five.
                # Bonferroni on the j largest residual cones among the
                # required outsiders gives a rigorous prefix cutoff.
                z=sorted((cone[x]&~blocked).bit_count() for x in candidates)[:need]
                if any(blocked.bit_count()+sum(z[-j:])-comb(j,2)>tar for j in range(1,need+1)):
                    return
            for x in candidates:
                walk(A+(x,),d+1,None,blocked if rev else blocked|cone[x])
            return
        if d==nr:
            X=tuple(x for x in pool if x not in A) if rev else A
            z=0; active=0
            for x in X: z|=cone[x]; active|=U^x
            if active!=sup or z.bit_count()>tar: return
            blocked=z
        if d==nr+len(rest):
            verify(m,X,blocked,stats)
            return
        for x in layers[rest[d-nr]]:
            z=blocked|cone[x]
            if z.bit_count()<=tar and not any(comp(x,y) for y in X):
                # If reverse coding is used, the prefix key must explicitly
                # distinguish rank-four omissions from actual other ranks.
                walk(A+(x,),d+1,X+(x,),z)
    walk((),0,None,0)

try:
    for m in (112,111,110,109,108,107,106):
        stats=Counter()
        jobs=[]
        for p,c in profiles(4,63,126-m):
            if not p: continue
            for q,d in profiles(3,84,126-m):
                if c+d>126-m: continue
                shape=p+tuple(9-k for k in q)
                for v in supports(p.count(4),126-m+len(p)-d):
                    jobs.append((shape,v))
        # Run the large balanced cases first; do not confuse unfinished
        # asymmetric subcases with completed balanced cases.
        jobs.sort(key=lambda z:(min(z[0].count(4),comb(z[1],5)-z[0].count(4)
                                     if z[1]>=5 else 0)+len(z[0])-z[0].count(4),z[1]))
        print("size, support/rank jobs:",m,len(jobs),flush=True)
        for jj,(shape,v) in enumerate(jobs):
            clock()
            run(m,shape,v,stats)
            if len(shape)>=15 or (jj+1)%10==0:
                print("closed job",jj+1,dict(Counter(shape)),v,dict(stats),flush=True)
        print("CERTIFIED no violation at size",m,dict(stats),flush=True)
except Timed:
    print("UNKNOWN size",m,"completed jobs",jj,"of",len(jobs),
          "unfinished ranks/support",dict(Counter(shape)),v,dict(stats),flush=True)
except Found:
    pass
```
