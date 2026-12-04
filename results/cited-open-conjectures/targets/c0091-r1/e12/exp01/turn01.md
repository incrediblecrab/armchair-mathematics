```python
import os, tempfile, time, itertools, pickle, shutil
from collections import Counter
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="fiveport17_"))
print("workspace", work, "C++ compiler", shutil.which("g++"), flush=True)
src = r'''
import itertools
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver

P = tuple(itertools.permutations(range(5)))
ends = ((0,2),(0,3),(1,2),(1,3),(2,3))
shore = ((1,0,2,3),(0,1,3,2))
portgens = [tuple(ends.index(tuple(sorted((s[a],s[b])))) for a,b in ends) for s in shore]

def dih(n):
    return {tuple((i+d*j)%n for j in range(n)) for i in range(n) for d in (-1,1)}

@lru_cache(None)
def bracelets(n):
    ds = dih(n)
    out = set()
    for k in range(min(5,n)+1):
        for pos in itertools.combinations(range(n),k):
            w = tuple(int(i in pos) for i in range(n))
            if w in out: continue
            out.add(min(tuple(w[j] for j in d) for d in ds))
    return sorted(out)

def shapes():
    def rec(n,k,lo,ws):
        if not n:
            if not k: yield tuple(ws)
            return
        for t in range(max(3,len(lo)),n+1):
            if 0 < n-t < 3: continue
            for w in bracelets(t):
                if t==len(lo) and w<lo: continue
                q=sum(w)
                if q<=k and k-q<=n-t:
                    yield from rec(n-t,k-q,w,ws+[w])
    return rec(17,5,(),[])

@lru_cache(None)
def orbitreps(gs):
    unseen=set(P)
    res=[]
    for p in P:
        if p not in unseen: continue
        unseen.remove(p); res.append(p); todo=[p]
        while todo:
            x=todo.pop()
            for y in [tuple(x[j] for j in g) for g in gs]+[tuple(g[j] for j in x) for g in portgens]:
                if y in unseen: unseen.remove(y); todo.append(y)
    return tuple(res)

def orders(ws):
    off=0; gs=set(); ident=tuple(range(5))
    for ix,w in enumerate(ws):
        a=[i for i,f in enumerate(w) if f]; k=len(a)
        for d in dih(len(w)):
            if all(w[i]==w[d[i]] for i in range(len(w))):
                g=list(ident)
                for j,i in enumerate(a): g[off+j]=off+a.index(d[i])
                gs.add(tuple(g))
        if k and ix and ws[ix-1]==w:
            g=list(ident)
            g[off-k:off],g[off:off+k]=g[off:off+k],g[off-k:off]
            gs.add(tuple(g))
        off+=k
    return orbitreps(tuple(sorted(gs-{ident})))

def geometry(ws):
    mark=[]; free=[]; cyc={}; start=9
    for w in ws:
        n=len(w)
        for i,b in enumerate(w):
            v=start+i
            (mark if b else free).append(v)
            cyc[v]=(start+(i-1)%n,start+(i+1)%n)
        start+=n
    edges=[(u,v) for u,v in itertools.combinations(free,2) if v not in cyc[u]]
    return mark,free,cyc,edges

def basegraph(ws,p):
    mark,free,cyc,edges=geometry(ws)
    adj=[[] for _ in range(26)]
    def join(a,b): adj[a].append(b); adj[b].append(a)
    join(0,1)
    for i,(a,b) in enumerate(ends): join(a,4+i); join(b,4+i)
    for v,(a,b) in cyc.items(): join(v,b)
    for v,i in zip(mark,p): join(v,4+i)
    return adj

def matchings(ws):
    mark,free,cyc,edges=geometry(ws)
    base=basegraph(ws,P[0])
    # Connectivity depends on the marked set, not the port order.
    cc={}; ncc=0
    for v in range(26):
        if v in cc: continue
        st=[v]; cc[v]=ncc
        while st:
            for u in base[st.pop()]:
                if u not in cc: cc[u]=ncc; st.append(u)
        ncc+=1
    ms=[]; nums={e:i for i,e in enumerate(edges)}
    def rec(left,es):
        if not left:
            if ncc>1:
                uf=list(range(ncc))
                def root(i):
                    while uf[i]!=i: i=uf[i]
                    return i
                for j in es:
                    u,v=edges[j]; uf[root(cc[u])]=root(cc[v])
                if any(root(i)!=root(0) for i in range(1,ncc)): return
            ms.append(tuple(es)); return
        u,*r=left
        for i,v in enumerate(r):
            j=nums.get((u,v))
            if j is not None: rec(r[:i]+r[i+1:],es+[j])
    rec(free,[])
    be=[bytearray((len(ms)+7)//8) for _ in edges]
    for i,m in enumerate(ms):
        for j in m: be[j][i>>3] |= 1<<(i&7)
    return ms,[int.from_bytes(b,'little') for b in be]

def valid(adj,c):
    return len(c)==len(adj) and all(len(set(ns))==3 and all(c[v]!=c[u] for u in ns) and len({c[u] for u in ns})==2 for v,ns in enumerate(adj))

def unrestricted(adj,limit=26):
    c=[-1]*26; counts=[0]*27
    pairs=[[tuple(x for x in adj[w] if x!=v) for w in adj[v]] for v in range(26)]
    def rec(k,d):
        counts[d]+=1
        if d==26: return tuple(c)
        bestkey=None
        for v in range(26):
            if c[v]>=0: continue
            m=(1<<min(limit,k+1))-1; score=0
            for u in adj[v]:
                if c[u]>=0: m &= ~(1<<c[u]); score+=2
            for u,w in pairs[v]:
                a,b=c[u],c[w]
                if a>=0 and b>=0:
                    if a==b: m &= ~(1<<a)
                    else: m &= (1<<a)|(1<<b)
                    score+=4
                elif max(a,b)>=0: score+=1
            if not m: return
            key=(m.bit_count(),-score,v)
            if bestkey is None or key<bestkey: bestkey=key; x=v; opts=m
        while opts:
            bit=opts&-opts; opts-=bit
            t=bit.bit_length()-1; c[x]=t
            ans=rec(max(k,t+1),d+1)
            if ans is not None: return ans
        c[x]=-1
    ans=rec(0,0)
    if ans is not None: assert valid(adj,ans)
    return ans,counts

def runorder(ws,p,ms,be):
    base=basegraph(ws,p); mark,free,cyc,edges=geometry(ws)
    def X(v,t): return 1+4*v+t
    def guard(j): return 105+j
    bad=[(a,b,c) for a,b,c in itertools.product(range(4),repeat=3) if len({a,b,c})!=2]
    cnf=[]
    for v in range(26):
        cnf.append([X(v,t) for t in range(4)])
        cnf.extend([-X(v,t),-X(v,s)] for t,s in itertools.combinations(range(4),2))
    cnf.extend([[X(0,0)],[X(1,1)]])
    def proper(u,v,h):
        cnf.extend(h+[-X(u,t),-X(v,t)] for t in range(4))
    def triple(vs,h):
        a,b,c=vs
        cnf.extend(h+[-X(a,t),-X(b,s),-X(c,r)] for t,s,r in bad)
    for u,ns in enumerate(base):
        for v in ns:
            if u<v: proper(u,v,[])
        if len(ns)==3: triple(ns,[])
    for j,(u,v) in enumerate(edges):
        h=[-guard(j)]
        proper(u,v,h); triple((*cyc[u],v),h); triple((*cyc[v],u),h)
    rem=(1<<len(ms))-1; calls=fails=0; cand=None
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while rem:
            bit=rem&-rem; i=bit.bit_length()-1; m=ms[i]
            calls+=1
            if sol.solve(assumptions=[guard(j) for j in m]):
                model=sol.get_model()
                c=tuple(next(t for t in range(4) if model[X(v,t)-1]>0) for v in range(26))
                allowed={}
                for v in free:
                    a,b=(c[w] for w in cyc[v])
                    allowed[v]=({a,b} if a!=b else set(range(4))-{a})-{c[v]}
                outside=0
                for j,(u,v) in enumerate(edges):
                    if c[u] not in allowed[v] or c[v] not in allowed[u]: outside|=be[j]
                assert not (bit&outside)
                assert all(len({c[w] for w in ns})==2 for ns in base if len(ns)==3)
                assert all(c[v]!=c[w] for v,ns in enumerate(base) for w in ns)
                rem &= outside
            else:
                fails+=1; adj=[ns[:] for ns in base]
                for j in m:
                    u,v=edges[j]; adj[u].append(v); adj[v].append(u)
                c,nodes=unrestricted(adj)
                if c is not None:
                    no4,proof=unrestricted(adj,4)
                    assert no4 is None
                    cand=(ws,p,[(u,v) for u,ns in enumerate(adj) for v in ns if u<v],c,proof)
                    break
                rem ^= bit
    return calls,fails,cand
'''
(work/"exp17.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import exp17 as e
start=time.monotonic()
configs=sorted(((s,e.orders(s)) for s in e.shapes()),key=lambda z:(-len(z[0]),tuple(map(len,z[0])),z[0]))
with (work/"configs.pkl").open("wb") as f: pickle.dump(configs,f)
cnt=Counter()
for s,ps in configs: cnt[tuple(map(len,s))]+=len(ps)
print("cycle type -> symmetry-reduced orders",sorted(cnt.items()), flush=True)
print("undecorated-by-port shapes",len(configs),"total orders",sum(cnt.values()),flush=True)
done=Counter(); totals=Counter(); last=None
for si,(s,ps) in enumerate(configs):
    ms,be=e.matchings(s)
    for pi,p in enumerate(ps):
        if ms:
            calls,fails,cand=e.runorder(s,p,ms,be)
            if cand:
                print("CANDIDATE",cand,flush=True)
                raise SystemExit
        else: calls=fails=0
        done[tuple(map(len,s))]+=1
        totals.update(orders=1,connected_matchings=len(ms),witnesses=calls-fails,unrestricted_impossible=fails)
        last=(si,pi)
        if time.monotonic()-start>190: break
    if time.monotonic()-start>190: break
print("complete through shape/order indices",last,"totals",dict(totals),"orders per type",dict(done),flush=True)
with (work/"pilot.pkl").open("wb") as f: pickle.dump((last,done,totals),f)
```
