```python
import itertools as I
import time
from collections import defaultdict, Counter
from functools import lru_cache

import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def enc(g, vs):
    return sum(((g[v] >> w) & 1) << j
               for j,(v,w) in enumerate(I.combinations(vs,2)))

# All obstructions involving one outside vertex, or two ADJACENT outside
# vertices. The latter are used to reject impossible successive replies.
ONE, TWO = defaultdict(set), defaultdict(set)
for p in I.permutations(range(7)):
    if p[0] > p[-1]:
        continue
    a = [0]*7
    for v,w in zip(p,p[1:]):
        a[v] |= 1<<w
        a[w] |= 1<<v
    ONE[enc(a,range(6))].add(a[6])
    if a[5] & 64:
        TWO[enc(a,range(5))].add((a[5]&31,a[6]&31))

def columns(ms,n):
    x = np.asarray(ms,dtype=np.uint64)
    return [int.from_bytes(np.packbits((x&(1<<i))!=0,bitorder='little').tobytes(),'little')
            for i in range(n)]

def parts(col, vs, live):
    out = [live]
    for v in vs:
        out = [x & ~col[v] for x in out]+[x & col[v] for x in out]
    return out

def extend(g, M, t):
    n=len(g)
    h=tuple(a|((1<<n) if (t>>v)&1 else 0) for v,a in enumerate(g))+(t,)
    raw=M+[m|(1<<n) for m in M]
    live=(1<<len(raw))-1
    col=columns(raw,n+1)
    for cc in I.combinations(range(n),5):
        vs=cc+(n,)
        bad=ONE.get(enc(h,vs))
        if bad:
            ps=parts(col,vs,live)
            for x in bad: live &= ~ps[x]
    return h,[raw[j] for j in bits(live)]

def seed(m):
    g=[0]*10
    def edge(v,w):
        g[v]|=1<<w
        g[w]|=1<<v
    for i in range(5): edge(i,i+1)
    for i in range(4): edge(i,i+6);edge(5,i+6)
    for i,(v,w) in enumerate(I.combinations(range(6,10),2)):
        if (m>>i)&1: edge(v,w)
    h,M=(),[0]
    for v in range(10):
        t=g[v]&((1<<v)-1)
        assert t in M
        h,M=extend(h,M,t)
    c=(0,1,2,3)
    return h,M,[(c,5)]+[(tuple(v for v in c if v!=i)+(4,),6+i) for i in c]

@lru_cache(None)
def layout(n):
    Q=list(I.combinations_with_replacement(range(n),4))
    ids={c:j for j,c in enumerate(Q)}
    return Q,ids

def pairs(g,M,col,full):
    E=[full]*len(M)
    for vs in I.combinations(range(len(g)),5):
        bad=TWO.get(enc(g,vs))
        if not bad: continue
        ps=parts(col,vs,full)
        kill=defaultdict(int)
        for t,s in bad:
            if ps[t]: kill[t]|=ps[s]
        for t,x in kill.items():
            if x:
                ok=~x
                for j in bits(ps[t]): E[j]&=ok
    return E

def node(g,M,req,runproj):
    n=len(g); full=(1<<len(M))-1; allv=(1<<n)-1
    N=[a|(1<<i) for i,a in enumerate(g)]
    Q,ids=layout(n)
    col=columns(M,n)
    idx={t:j for j,t in enumerate(M)}
    old=[1<<idx[t] for t in N]  # externally cloned old vertices
    @lru_cache(None)
    def dest(j):
        return sorted({ids[tuple(sorted(d))] for d in I.product(*(bits(N[i]) for i in Q[j]))})
    safe=[full&~(col[a]|col[b]|col[c]|col[d]) for a,b,c,d in Q]
    osafe=[allv&~(N[a]|N[b]|N[c]|N[d]) for a,b,c,d in Q]
    def immediate(j,r):
        return all(safe[d]&col[r] for d in dest(j))
    # The clone of any initially safe old reply is itself an admissible
    # fresh reply, so one deletion round is the ordinary optimistic FP.
    for c,r in req:
        if not immediate(ids[c],r): return 'L',None,0
    S=safe
    rounds=0
    if runproj:
        E=pairs(g,M,col,full)
        S=safe.copy()
        while True:
            @lru_cache(None)
            def pred(s):
                x=0
                for t in bits(s):
                    x|=E[t]
                    if x==full: break
                return x
            post=[pred(s) for s in S]
            nxt=[]
            for j,x in enumerate(S):
                for d in dest(j):
                    x &= post[d]
                    if not x: break
                nxt.append(x)
            if S==nxt: break
            S=nxt
            rounds+=1
            if any(not(S[ids[c]]&old[r]) for c,r in req):
                return 'T',None,rounds
    @lru_cache(None)
    def oldwins(d,r):
        return bool(old[r]&S[d]) if runproj else immediate(d,r)
    best=None
    for c,r in req:
        for d in dest(ids[c]):
            if any(oldwins(d,s) for s in bits(N[r]&osafe[d])): continue
            F=S[d]&col[r]
            if not F: return 'T',None,rounds
            key=(F.bit_count(),r,Q[d],c)
            if best is None or key<best[0]: best=key,F
    if best is None:return 'U',None,rounds
    key,F=best
    return 'B',(key[2],[M[j] for j in bits(F)]),rounds

# Test the type-game fixed point inside actual branches, not just at the
# roots. All admissible children of the selected obstruction are retained.
# Above the projection cutoff the ordinary optimistic fixed point is used.
masks=[31,55,62,63]
jobs={m:[] for m in masks}
st={m:Counter() for m in masks}
for m in masks:
    g,M,R=seed(m)
    jobs[m].append((g,M,R,None,None))
start=time.monotonic()
while any(jobs.values()) and time.monotonic()-start<246:
    for m in masks:
        if not jobs[m]:continue
        g,M,R,d,t=jobs[m].pop()
        if d is not None:
            R=R+[(d,len(g))]
            g,M=extend(g,M,t)
        n=len(g)
        if n>16:
            st[m]['order-frontier']+=1
            continue
        typ,mv,rd=node(g,M,R,n<=12 and len(M)<=2500)
        s=st[m]
        s[typ]+=1
        s['order']=max(s['order'],n)
        s['type-rounds']=max(s['type-rounds'],rd)
        if n<=11:
            print('shallow',m,n,t,typ,None if mv is None else len(mv[1]),rd,flush=True)
        if typ=='B':
            d,F=mv
            jobs[m].extend((g,M,R,d,t) for t in reversed(F))
        if time.monotonic()-start>=246:break
for m in masks:
    print('mask',m,dict(st[m]),'time-frontier',len(jobs[m]),flush=True)
print('elapsed',round(time.monotonic()-start,2))
```
