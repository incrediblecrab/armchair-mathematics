```python
from math import comb
from itertools import permutations
from collections import Counter
from functools import lru_cache
import time

# Mandatory support outside H; inside H rows can be absent or present.
# Thus one exclusion covers every subset of H as the actual holes.
R = range(128)
W = [comb(9,r) for r in range(10)]
D = 1023
bit = [1 << a for a in R]
dn = [[a^(1<<i) for i in range(7) if a>>i&1] for a in R]
up = [[a^(1<<i) for i in range(7) if not a>>i&1] for a in R]
faces = []
for I in R:
    f = {}
    for a in R:
        f[a&I] = f.get(a&I,0) | bit[a]
    faces.append(tuple(f.values()))
tests = {k:[(I,comb(9,k-I.bit_count()),
             tuple(((1<<(10-k+I.bit_count()))-1)<<v
                   for v in range(k-I.bit_count()+1))) for I in R] for k in (7,8)}
def propagate(ds, opt):
    d = list(ds)
    cap = [9]*128
    for a in R:
        c = min((cap[b] for b in dn[a]),default=9)
        d[a] &= (1<<(c+1))-1
        if not (opt & bit[a]):
            if not d[a]: return
            c = d[a].bit_length()-2
        cap[a]=c
    lo = [0]*128
    for a in reversed(R):
        f = max((lo[b] for b in up[a]),default=0)
        d[a] &= ~((1<<f)-1)
        if not (opt & bit[a]):
            if not d[a]: return
            f=(d[a]&-d[a]).bit_length()
        lo[a]=f
    return tuple(d)

# For fixed support ranks, maximize a separable upper score subject to the
# antichain constraints. On each maximal chain, dynamic programming allows
# optional skips; row at depth t gets multiplier C(7,t). Average over all
# 7! chains (or an exactly rank-balanced smaller orbit of chains).
# A 7-cycle alone is not rank-transitive. Using all chains, memoize identical
# DP prefixes by their current distinguished mask and array of DP values.
K7 = [comb(7,i) for i in range(8)]
def chainbound(ds,opt,score,ceiling):
    # A second valid bound is obtained by a symmetric-chain decomposition
    # of the unweighted Boolean lattice; no factorial work at all.
    def one(C,weighted):
        V=[0]*11
        for a in C:
            mult=K7[a.bit_count()] if weighted else 1
            prev=V
            V=[-10**8]*11
            best=-10**8
            for t in range(11):
                if t and ds[a]>>(t-1)&1:
                    best=max(best,prev[t-1]+mult*score[a][t-1])
                V[t]=max(best,prev[t] if opt&bit[a] else -10**8)
            # V[t]: previous processed row had rank <t; process rows
            # from top to bottom so the newly chosen rank must increase.
        return V[10]
    ub=sum(one(C,False) for C in SCD)
    if ub<ceiling: return ub
    # Every permutation of a natural chain obtained by a coordinate
    # relabeling is equally likely. Aggregate equal score signatures.
    sig = [(ds[a],bool(opt&bit[a]),tuple(score[a][r] if ds[a]>>r&1 else 0
                                         for r in range(10))) for a in R]
    ids={}
    ident = [ids.setdefault(s,len(ids)) for s in sig]
    freq=Counter(tuple(ident[a] for a in C) for C in CHAINS)
    reps={ident[a]:a for a in R}
    return min(ub,sum(n*one([reps[i] for i in s],True) for s,n in freq.items())//5040)

SCD=[(0,)]
for i in range(7):
    SCD=[t for c in SCD for t in
         (c+(c[-1]|1<<i,),tuple(a|1<<i for a in c[:-1])) if t]
SCD=[c[::-1] for c in SCD]
CHAINS=[]
for p in permutations(range(7)):
    a=0
    c=[a]
    for i in p:
        a |= 1<<i
        c.append(a)
    CHAINS.append(c[::-1])

def search(H,v,limit,seconds):
    opt=sum(bit[a] for a in H)
    seen=set()
    stats=Counter()
    deadline=time.monotonic()+seconds
    cutoff=80085
    def rec(raw):
        ds=propagate(raw,opt)
        if ds is None or ds in seen: return
        if len(seen)>=limit or time.monotonic()>deadline: raise TimeoutError
        seen.add(ds)
        by={}
        for a,m in enumerate(ds):
            if m: by[m]=by.get(m,0)|bit[a]

        @lru_cache(None)
        def witness(inter):
            P=F=0
            for m,where in by.items():
                if m&inter:
                    P |= where
                    if not m&~inter: F |= where&~opt
            return P,F
        def gaps(I,intervals):
            out=[]
            for inter in intervals:
                P,F=witness(inter)
                for face in faces[I]:
                    if not P&face: return None
                    if not F&face: out.append((P&face,inter))
            return out
        best=None
        for I,_,intervals in tests[8]:
            g=gaps(I,intervals)
            if g is None: continue
            if not g:
                stats['forced8']+=1
                return
            if best is None or len(g)<len(best): best=g

        score=[[10*w for w in W] for a in R]
        charge=0
        # A seven-test with vulnerable cells g is certainly shattered if
        # one selected orbit witnesses ALL cells in g. Charge only ONE row
        # per test to avoid double counting, preferentially its rank-9
        # or rank-7 endpoint witness. Different tests may use the same row.
        for I,mult,intervals in tests[7]:
            g=gaps(I,intervals)
            if g is None: continue
            if not g:
                charge+=3*mult
                continue
            aff,rr=g[0]
            for p,m in g[1:]:
                aff &= p
                rr &= m
            if not aff or not rr: continue
            anchors=[127^I,I]
            while aff:
                b=aff&-aff
                anchors.append(b.bit_length()-1)
                aff ^= b
            a=next((a for a in anchors if all(p&bit[a] for p,_ in g) and ds[a]&rr),None)
            if a is not None:
                for r in range(10):
                    if ds[a]&rr&(1<<r): score[a][r]-=3*mult
        ub=sum(max([score[a][r] for r in range(10) if ds[a]>>r&1]
                   +([0] if opt&bit[a] else [])) for a in R)-charge
        if ub<cutoff:
            stats['charged-row']+=1
            return
        ub=chainbound(ds,opt,score,cutoff+charge)-charge
        if ub<cutoff:
            stats['charged-chain']+=1
            return
        if best is not None:
            for affected,inter in best:
                child=list(ds)
                while affected:
                    b=affected&-affected
                    child[b.bit_length()-1]&=~inter
                    affected^=b
                hit=rec(child)
                if hit is not None: return hit
            return

        # All eight-tests already have a missing cell. Optional rows can
        # safely stay optional unless we need to branch on presence. Use a
        # direct candidate and record unresolved rather than assume presence.
        free=[a for a in R if ds[a].bit_count()>1]
        if free:
            a=min(free,key=lambda a:(ds[a].bit_count(),-max(score[a][r]
                                              for r in range(10) if ds[a]>>r&1)))
            for r in range(10):
                if ds[a]>>r&1:
                    child=list(ds)
                    child[a]=1<<r
                    hit=rec(child)
                    if hit is not None:return hit
            return
        tab=[(a,m.bit_length()-1) for a,m in enumerate(ds) if m]
        def h(k):
            return sum(mult for I,mult,ints in tests[k] if all(
                len({a&I for a,r in tab if inter>>r&1})==len(faces[I]) for inter in ints))
        if (all(a==b or a&b!=a or r>s for a,r in tab for b,s in tab)
                and h(8)==0 and 10*(sum(W[r] for _,r in tab)-8008)-3*h(7)>=5):
            return tab
        if any(ds[a] and opt&bit[a] for a in R):
            raise TimeoutError
    try:
        hit=rec((D^(3<<v),)*128)
        return ('hit' if hit is not None else 'excluded',len(seen),dict(stats),hit)
    except TimeoutError:
        return ('open',len(seen),dict(stats),None)

start=time.monotonic()
jobs=[]
for t in range(8):
    H=tuple(sorted({0,(1<<t)-1}))
    jobs.append((f'previous-0+size{t}',H,(0,1)))
for dim in range(1,8):
    for k in range(8-dim):
        fixed=((1<<k)-1)<<dim
        H=tuple(fixed|a for a in range(1<<dim))
        jobs.append((f'face-d{dim}-base{k}',H,range(5)))
for t in (1,2,3):
    H=tuple(a for a in R if a.bit_count()<=t)
    jobs.append((f'ball-{t}',H,range(5)))
for name,H,vs in jobs:
    if time.monotonic()-start>265: break
    ans=[]
    for v in vs:
        s,n,why,tab=search(H,v,160,min(2.4,max(.1,270-(time.monotonic()-start))))
        ans.append((v,s,n,why))
        if tab is not None:
            print("CANDIDATE SECTION",tab,flush=True)
            break
    print(name,len(H),ans,flush=True)
    if tab is not None: break
```
