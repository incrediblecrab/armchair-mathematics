```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start = time.monotonic()
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def seed(m):
    g = [0]*12
    E = [(i,i+1) for i in range(6)] + [(v,7+i) for i in range(5) for v in (i,6)]
    E += [e for h,e in enumerate(combinations(range(7,12),2)) if m>>h&1]
    for i,j in E:
        g[i] |= 1<<j
        g[j] |= 1<<i
    return tuple(g)

states = ((tuple(range(5)),6),) + tuple(
    (tuple(j for j in range(6) if j!=i),7+i) for i in range(5))
def ext(g,a):
    return tuple(x|((a>>i&1)<<len(g)) for i,x in enumerate(g))+(a,)

def pos(i,j):
    if i>j: i,j=j,i
    return j*(j-1)//2+i

paths = {}
one, two = {}, {}
for p in permutations(range(8)):
    if p[0]>p[-1]: continue
    c=sum(1<<pos(i,j) for i,j in zip(p,p[1:]))
    paths[c]=p
    one.setdefault(c%2**21,set()).add(c>>21)
    two.setdefault(c%2**15,{}).setdefault((c>>15)&63,[set(),set()])[c>>27].add((c>>21)&63)
assert len(paths)==20160

@lru_cache(None)
def subsets(n,j):
    V=tuple(combinations(range(n),j))
    return V,np.array(V,dtype=np.intp)
def codes(g,j):
    V,X=subsets(len(g),j)
    A=np.array(g,dtype=np.int64)
    c=np.zeros(len(V),dtype=np.int32)
    for b in range(1,j):
        adj=A[X[:,b]]
        for a in range(b):
            c |= (((adj>>X[:,a])&1) << pos(a,b)).astype(np.int32)
    return zip(V,map(int,c))
@lru_cache(maxsize=24000)
def lift(V):
    t=[0]
    for v in V: t += [a+(1<<v) for a in t]
    return tuple(t)
@lru_cache(maxsize=12000)
def zero(n,S):
    z=1
    for i in bits(((1<<n)-1)^S): z |= z<<(1<<i)
    return z

def goods(g):
    n=len(g); bad=0
    for V,c in codes(g,7):
        if c in one:
            L=lift(V); z=zero(n,L[-1])
            for p in one[c]: bad |= z<<L[p]
    return ((1<<(1<<n))-1)^bad

def forced(g,W):
    N=[a|1<<v for v,a in enumerate(g)]
    M={}
    for C,r in W:
        assert all(not (N[v]>>r&1) for v in C)
        # Keep a legal labelled move for every robber/destination-support
        # key. Destination multisets with this key have identical domains.
        for dd in product(*(tuple(bits(N[v])) for v in C)):
            esc=N[r]
            for v in dd: esc &= ~N[v]
            if esc: continue
            s=0
            for v in dd: s |= 1<<v
            key=(r,s)
            old=M.get(key)
            if old is None or dd<old[1]: M[key]=(C,dd)
    return M

def analyse(g,W):
    n=len(g); M=forced(g,W); good=goods(g)
    d={(r,s):good & (zero(n,s|1<<r)<<(1<<r)) for r,s in M}
    if not d: return M,d,d,{}
    key=lambda k:(d[k].bit_count(),k)
    ks=sorted(d,key=key)
    if not d[ks[0]]: return M,d,d,{}
    U=0; minimal=[]; seen=set()
    for k in ks:
        v=d[k]; U |= v
        if v in seen: continue
        seen.add(v)
        if not any((d[j]&v)==d[j] for j in minimal): minimal.append(k)
    blocks=[]
    for V,c in codes(g,6):
        cases=two.get(c)
        if not cases: continue
        L=lift(V); S=L[-1]; z=zero(n,S)
        cls={p:(z<<L[p])&U for p in cases}
        mp={}
        for p,(q0,q1) in cases.items():
            if not cls[p]: continue
            x=y=0
            for q in q0: x |= cls[q]
            for q in q1: y |= cls[q]
            if x or y: mp[L[p]]=(x,y)
        if mp: blocks.append((S,mp))
    rows={}; live=U; death={}
    while True:
        targets=sorted(((d[k]&live,k) for k in minimal),key=lambda w:(w[0].bit_count(),w[1]))
        if not targets[0][0]: break
        killed=0
        for a in bits(live):
            if a not in rows:
                x=y=0
                for S,mp in blocks:
                    t=mp.get(a&S)
                    if t: x|=t[0]; y|=t[1]
                rows[a]=(U&~(x&y))|(1<<a)
            for q,k in targets:
                if not rows[a]&q:
                    killed |= 1<<a
                    death[a]=k
                    break
        if not killed: break
        live ^= killed
    return M,d,{k:v&live for k,v in d.items()},death

# Independent replay: DFS produces an ordered path, then check every pair
# directly on the actual graph. No obstruction tables used for replay.
proof_counts=Counter()
def findpath(g):
    n=len(g)
    def visit(p,last,avail):
        if len(p)==8: return p
        take=g[last]&avail
        while take:
            b=take&-take; take^=b
            v=b.bit_length()-1
            q=visit(p+(v,),v,avail&~(g[last]|b))
            if q: return q
    for v in range(n):
        q=visit((v,),v,((1<<n)-1)^(1<<v))
        if q:
            assert len(set(q))==8
            assert all((g[q[i]]>>q[j]&1)==int(j==i+1) for i in range(8) for j in range(i+1,8))
            return q
    return None

def replay(g,W,M,d,death,k,accepted):
    n=len(g); good_cache={}; pair_cache={}; proven=set(); active=set()
    def raw(key):
        C,dd=M[key]; r,s=key
        assert (C,r) in W and len(C)==len(dd)==5
        assert all(c==v or g[c]>>v&1 for c,v in zip(C,dd))
        assert s==sum(1<<v for v in set(dd))
        assert not any(all(u!=v and not(g[v]>>u&1) for v in dd) for u in bits(g[r]|1<<r))
        return (a for a in range(1<<n) if (a>>r)&1 and not a&s)
    def initial(key):
        out=[]
        for a in raw(key):
            if a not in good_cache:
                good_cache[a]=findpath(ext(g,a))
                if good_cache[a]: proof_counts['single paths']+=1
            if not good_cache[a]: out.append(a)
        assert sum(1<<a for a in out)==d[key]
        return out
    def incompatible(a,b):
        if a==b: return False
        key=tuple(sorted((a,b)))
        if key not in pair_cache:
            h=ext(g,a)
            for e in (0,1):
                if not findpath(ext(h,b|(e<<n))): break
            else:
                pair_cache[key]=True
                proof_counts['two-edge path pairs']+=1
                return True
            pair_cache[key]=False
        return pair_cache[key]
    # Deletions are inserted in chronological order, by simultaneous rounds.
    rank={a:i for i,a in enumerate(death)}
    def reject(a):
        if a in proven: return
        assert a not in active
        active.add(a)
        for b in initial(death[a]):
            if incompatible(a,b): continue
            assert b in death and rank[b]<rank[a]
            reject(b)
        active.remove(a); proven.add(a)
    A=set(accepted)
    possible=set(initial(k))
    assert A<=possible
    for a in sorted(possible-A): reject(a)
    proof_counts['pruning steps']+=len(proven)
    proof_counts['replayed nodes']+=1

def choice(d,p):
    return min(d,key=lambda k:(p[k].bit_count(),d[k].bit_count(),k))

out={}; openroots=[]; examples=[]
for m in range(1024):
    g=seed(m)
    if findpath(g):
        out[m]='path'; continue
    M,d,p,death=analyse(g,states)
    k=choice(d,p)
    if not p[k]:
        out[m]='joint' if d[k] else 'single'
        replay(g,states,M,d,death,k,[])
        if d[k] and len(examples)<5:
            examples.append((m,k,M[k],list(bits(d[k])),[(a,death[a],M[death[a]],list(bits(d[death[a]]))) for a in bits(d[k])]))
    else:
        out[m]='open'
        openroots.append((p[k].bit_count(),d[k].bit_count(),m))
    if m%128==127:
        print("progress",m,round(time.monotonic()-start,1),Counter(out.values()),flush=True)
print("ROOTS",Counter(out.values()),"seconds",round(time.monotonic()-start,1),flush=True)
print("joint masks",[m for m in out if out[m]=='joint'],flush=True)
print("open minima (after,before)",sorted(Counter(t[:2] for t in openroots).items()),flush=True)
print("example moves (C,ordered destinations)",examples,flush=True)
print("root replay",proof_counts,flush=True)

# Depth-two pilot. A cutoff is never used as a proof leaf.
def tree(g,W,depth):
    if time.monotonic()-start>261: return None
    M,d,p,death=analyse(g,W)
    if not d: return None
    k=choice(d,p); A=list(bits(p[k]))
    if A and (not depth or len(A)>4): return None
    C,dd=M[k]; D=tuple(sorted(dd))
    children=[]
    for a in A:
        child=tree(ext(g,a),W+((D,len(g)),),depth-1)
        if child is None: return None
        children.append((a,child))
    replay(g,W,M,d,death,k,A)
    return (C,k[0],dd,children)
closed=[]; attempted=0
for post,pre,m in sorted(openroots):
    if time.monotonic()-start>255: break
    attempted+=1
    t=tree(seed(m),states,2)
    if t is not None:
        closed.append(m)
        if len(closed)<=6: print("branch proof",m,t,flush=True)
print("pilot attempted",attempted,"closed",closed,"remaining after pilot",len(openroots)-len(closed),
      "replay totals",proof_counts,"seconds",round(time.monotonic()-start,1),flush=True)
```
