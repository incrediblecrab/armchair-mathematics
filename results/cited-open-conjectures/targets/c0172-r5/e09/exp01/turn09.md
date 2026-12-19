```python
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from collections import Counter
import time, numpy as np

start=time.monotonic()
def union(it): return reduce(or_,it,0)
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
@lru_cache(None)
def traces(k):
    if k==1: return ((0,),)
    return tuple(t+(c,) for t in traces(k-1) for c in range(min(3,max(t)+1)+1) if c!=t[-1])
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any(a&x==a for a in ans): ans.append(x)
    return ans
def capsets(k):
    T=traces(k); n=len(T); out=set()
    for i in range(1+(3 if k<=6 else 2)):
        h=4**i
        C=[np.repeat(row,h) for row in np.array(T).T]+[np.tile(np.arange(h)//4**j%4,n) for j in range(i)]
        @lru_cache(None)
        def tri(f):
            a,b,c=f
            ok=(C[a]!=C[b])&(C[b]!=C[c])&(C[a]!=C[c])
            return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        for D in disks(k,i):
            w=(1<<(n*h))-1
            for f in D: w&=tri(tuple(sorted(f)))
            if i==0: c=w
            elif i==1: c=sum(1<<j for j in range(n) if (w>>(4*j))&15)
            else:
                z=np.frombuffer(w.to_bytes(n*h//8,"little"),np.uint8).reshape(n,h//8)
                c=int.from_bytes(np.packbits(z.any(axis=1),bitorder="little").tobytes(),"little")
            assert c
            out.add(c)
    return minimal(out)

@lru_cache(None)
def parts(g):
    runs=[]
    for j,c in enumerate(g):
        if not j or c!=g[j-1]: runs.append([])
        runs[-1].append(j)
    m=len(runs); quads=list(combinations(range(m),4))
    def nc(p): return not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in quads)
    def rec(p):
        j=len(p)
        if j==m:
            if nc(p):
                for a,b in combinations(range(max(p)+1),2):
                    if g[runs[p.index(a)][0]]==g[runs[p.index(b)][0]] and nc(tuple(a if z==b else z for z in p)):
                        return
                yield tuple(tuple(x for j,R in enumerate(runs) if p[j]==z for x in R) for z in range(max(p)+1))
        else:
            for z in range(max(p,default=-1)+2):
                if z not in p or g[runs[p.index(z)][0]]==g[runs[j][0]]:
                    yield from rec(p+(z,))
    return tuple(rec(()))
def kempe(k):
    T=traces(k); idx={t:j for j,t in enumerate(T)}; rules=[]
    for t in T:
        row=[]
        for d in (1,2,3):
            opts=[]
            for B in parts(tuple(x not in (0,d) for x in t)):
                ss=[t]
                for U in B:
                    ss += [tuple(c^d if j in U else c for j,c in enumerate(s)) for s in ss]
                opts.append(union(1<<idx[norm(s)] for s in ss))
            row.append(minimal(opts))
        rules.append(row)
    @lru_cache(None)
    def prune(r):
        h=sum(1<<j for j in bits(r) if all(any(s&r==s for s in opt) for opt in rules[j]))
        return h if h==r else prune(h)
    return prune

# Mixed triangles of a polygon form a strip separating the consecutive
# seam P and its complementary arc Q. Start on the edge (p0,q0).
# A frontier stores a row per seam trace: current q color and the
# downward closure of jointly realizable neighbor supplies to q.
sat=lambda m: 15 if m.bit_count()>=3 else m
masks=[m for m in range(16) if sat(m)==m]
down=[sum(1<<s for s in masks if m&s==s) for m in range(16)]
@lru_cache(None)
def rows(X):
    r=[]
    for c in range(4):
        z=(X>>(16*c))&65535
        r.extend((c,s) for s in bits(z) if not any(u!=s and u&s==s for u in bits(z)))
    return r
@lru_cache(None)
def advQ(X,p,deg,ear,mark):
    # A nonempty off-Q wing can be replaced by one unmarked ear,
    # by the edge-rooted antichain closure in the preceding experiment.
    out=0
    for q,s in rows(X):
        for r in range(4):
            if ear and q==r or mark and len({p,q,r})!=3: continue
            for e in (range(4) if ear else (-1,)):
                extra=(1<<e) if ear else 0
                if not mark and (s|(1<<r)|extra).bit_count()<min(3,deg+1+ear): continue
                a=15 if mark else sat((1<<p)|(1<<q)|extra)
                out|=down[a]<<(16*r)
    return out
@lru_cache(None)
def advP(X,p,r,mark):
    out=0
    for q,s in rows(X):
        if mark and len({p,r,q})!=3: continue
        a=15 if mark else sat(s|(1<<r))
        out|=down[a]<<(16*q)
    return out
@lru_cache(None)
def endok(X,d): return any(s.bit_count()>=d for c,s in rows(X))
def packed(F): return int.from_bytes(np.asarray(F,dtype="<u8").tobytes(),"little")
def take_min(D):
    out={}; keys=[]
    for v in sorted(D,key=lambda x:(x.bit_count(),x)):
        if not any(a&v==a for a in keys):
            keys.append(v); out[v]=D[v]
    return out
def store(group,F,w):
    x=packed(F)
    if x not in group: group[x]=(F,w)

KMAX=8
# seeds[j][d] collects incoming frontiers with j seam vertices and the
# active q's core degree d, capped at 3. Marked tips already supply 3.
seeds=[[{} for _ in range(4)] for j in range(KMAX+1)]
store(seeds[1][1],(sum(down[1]<<(16*q) for q in range(4)),),())
for j in range(1,KMAX+1):
    T=traces(j); n=len(T); p=[t[-1] for t in T]
    active=[take_min(D) for D in seeds[j]]; processed=[set() for _ in range(4)]
    qsteps=0
    while True:
        fresh=[[(v,F,w) for v,(F,w) in D.items() if v not in processed[d]] for d,D in enumerate(active)]
        if not any(fresh): break
        for d,items in enumerate(fresh):
            for v,F,w in items:
                processed[d].add(v)
                for e in (0,1):
                    for m in (0,1):
                        G=tuple(advQ(x,c,d,e,m) for x,c in zip(F,p)); qsteps+=1
                        store(active[2+e],G,w+(("Q",e,m),))
        active=[take_min(D) for D in active]
    if j>=4:
        A={}
        for d,D in enumerate(active):
            for F,w in D.values():
                a=sum(1<<i for i,x in enumerate(F) if endok(x,d))
                A.setdefault(a,w)
        amin=minimal(A); caps=capsets(j); prune=kempe(j); full=(1<<n)-1
        assert all(prune(c)==c for c in caps)
        counts=Counter(); op=[]
        for a in amin:
            r=full^a; h=prune(r)
            if not h: key="empty Kempe survivor"
            elif any(not c&r for c in caps): key="auxiliary cap before pruning"
            elif any(not c&h for c in caps): key="auxiliary cap after pruning"
            else:
                key="open"
                if len(op)<2: op.append((A[a],a.bit_count(),h.bit_count(),sum(c&h==c for c in caps)))
            counts[key]+=1
        print("k, terminal signatures/minima, smallest allowed, cap minima, outcomes, open examples:",
              j,(len(A),len(amin)),min(a.bit_count() for a in amin),len(caps),dict(counts),op,flush=True)
    print("prefix, Q-closed frontier sizes by degree 1..3, Q transitions, seconds:",
          j,[len(D) for D in active[1:]],qsteps,round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>210: break
    pos={t:i for i,t in enumerate(T)}
    for l in range(j+1,KMAX+1):
        # A P-wing has only seam vertices, so fully marking every one
        # of its faces is a genuine worst case. Include every triangulation.
        nxt=traces(l); delta=l-j; ix=[pos[t[:j]] for t in nxt]
        for W in disks(delta+1,0):
            edges={tuple(sorted((a,b))) for f in W for a,b in combinations(f,2)}
            valid=[all(t[j-1+a]!=t[j-1+b] for a,b in edges) for t in nxt]
            for d,D in enumerate(active):
                for F,w in D.values():
                    for m in (0,1):
                        G=tuple(advP(F[v],t[j-1],t[-1],m) if ok else 0 for t,v,ok in zip(nxt,ix,valid))
                        store(seeds[l][min(3,d+1)],G,w+(("P",delta,W,m),))
```
