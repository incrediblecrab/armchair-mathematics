```python
import itertools as I
from collections import Counter
import networkx as nx
import time

# Test the exceptional five-shores for perfect-matching parity. If x=(L-p)/2
# has no odd cut below 3, six fair signed-cut units plus one empty unit
# certify 7:3. Otherwise an admissible bad shore has size five, is crossed
# five times by p and twice by x, and has a boundary of length exactly nine.
D=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in D.edges())
ix={e:j for j,e in enumerate(E)}
F=[t for t in I.combinations(range(12),3) if all(e in ix for e in I.combinations(t,2))]
B=[tuple(i for i,t in enumerate(F) if u in t and v in t) for u,v in E]
inc=[sum(1<<j for j,e in enumerate(E) if u in e) for u in D]
def cut(S):
    m=0
    for u in S:m^=inc[u]
    return m
def pm(s):
    if not s:
        yield 0
        return
    u=min(s)
    for v in D[u]:
        if v in s:
            j=ix[tuple(sorted((u,v)))]
            for m in pm(s-{u,v}):yield m|(1<<j)
MM=list(pm(set(D)))
AA=list(nx.isomorphism.GraphMatcher(D,D).isomorphisms_iter())
def edgeperm(a):
    return [ix[tuple(sorted((a[u],a[v])))] for u,v in E]
AP=[edgeperm(a) for a in AA]
def img(a,p):
    return sum(1<<a[j] for j in range(30) if p>>j&1)

types=set()
for S in I.combinations(range(12),5):
    sm=sum(1<<u for u in S)
    h=cut(S)
    for m in MM:
        if (m&h).bit_count()==5:types.add((sm,m&h))
reps=[]
while types:
    sm,p=min(types)
    orb={(sum(1<<a[u] for u in D if sm>>u&1),img(b,p)) for a,b in zip(AA,AP)}
    types-=orb
    reps.append((sm,p,len(orb)))
print("five-shore / boundary-parity types:",len(reps),flush=True)

triples=[sum(1<<i for i in t) for t in I.combinations(range(7),3)]
full=(1<<35)-1
ti={t:i for i,t in enumerate(triples)}
rel=[[sum(1<<j for j,b in enumerate(triples) if 3-(a&b).bit_count()<=x)
      for a in triples] for x in range(5)]
traces=[]
for t in I.combinations(range(9),3):
    if any((t[(i+1)%3]-t[i])%9%2==0 for i in range(3)):continue
    spare=[0 if i in t else 1+sum(j not in t for j in range(i)) for i in range(9)]
    sets=[0]*9
    for c in range(7):
        start=spare.index(c);hit=0
        for d in range(9):
            i=(start+d)%9
            sets[i]|=hit<<c
            hit=0 if spare[i]==c else 1-hit
        assert hit==0
    assert all(x.bit_count()==3 and not x&sets[(i+1)%9] for i,x in enumerate(sets))
    traces.append(tuple(ti[x] for x in sets))
assert len(traces)==30

def cyclespace_patch(sm,p):
    S=[u for u in D if sm>>u&1]
    sub=set(S)
    inside=[j for j,(u,v) in enumerate(E) if u in sub and v in sub]
    cross=[j for j,(u,v) in enumerate(E) if (u in sub)!=(v in sub)]
    # A disconnected odd component of order 1 or 3 cannot send <=2 x units
    # across its boundary in a globally admissible assignment.
    if not nx.is_connected(D.subgraph(S)):return
    # Every complement component other than the odd component must have
    # all incident boundary lengths zero or leave the odd component <9.
    # Record nonbond cuts separately instead of assuming they are cycles.
    rims=nx.Graph()
    for j in cross:rims.add_edge(*B[j],j=j)
    if not nx.is_connected(rims):
        yield ("nonbond",)
        return
    assert all(d==2 for v,d in rims.degree())
    rim=[min(rims)]
    prev=None
    while True:
        nxt=min(w for w in rims[rim[-1]] if w!=prev)
        if nxt==rim[0]:break
        prev=rim[-1];rim.append(nxt)
    ce=[rims[u][rim[(i+1)%len(rim)]]["j"] for i,u in enumerate(rim)]
    relevant=[cut(T) for k in (1,3) for T in I.combinations(S,k)]
    checks=[[j for j in inside+cross if (t>>j)&1] for t in relevant]
    L=[(p>>j)&1 for j in range(30)]
    def shoreend(j):return next(u for u in E[j] if u in sub)
    def sols(r,k):
        if k==len(inside):
            if all(r[u]==0 for u in S):yield None
            return
        j=inside[k];u,v=E[j]
        lo=0
        if not any(u in E[h] for h in inside[k+1:]):lo=max(lo,r[u])
        if not any(v in E[h] for h in inside[k+1:]):lo=max(lo,r[v])
        for a in range(lo,min(r[u],r[v])+1):
            L[j]=2*a;r[u]-=a;r[v]-=a
            yield from sols(r,k+1)
            r[u]+=a;r[v]+=a
        L[j]=0
    for e,f in I.combinations_with_replacement(cross,2):
        r={u:4 for u in S}
        for j in (e,f):r[shoreend(j)]-=1;L[j]+=2
        for _ in sols(r,0):
            if any(sum(L[j] for j in jj)<9 for jj in checks):continue
            yield rim,ce,inside,tuple(L)
        L[e]-=2;L[f]-=2

def allowedtraces(rim,ce,inside,L):
    vs=set(rim)
    for j in inside:vs.update(B[j])
    # Contract all zero-length interior edges before assigning boundary sets.
    par=list(range(20))
    def root(a):
        while a!=par[a]:a=par[a]
        return a
    for j in inside:
        if L[j]==0:
            u,v=B[j];par[root(u)]=root(v)
    bd=[];i=0
    for u,j in zip(rim,ce):bd.append((root(u),i%9));i+=L[j]
    assert i==9
    pos=sorted({root(u) for u in vs})
    interior=set(pos)-{a for a,i in bd}
    cons=[]
    for j in inside:
        u,v=map(root,B[j]);x=L[j]//2
        if u!=v and x<3:cons.append((u,v,x))
    def extend(d):
        while True:
            changed=False
            for u,v,x in cons:
                for a,b in ((u,v),(v,u)):
                    if d[a]&(d[a]-1):continue
                    w=d[b]&rel[x][d[a].bit_length()-1]
                    if not w:return False
                    if w!=d[b]:d[b]=w;changed=True
            if not changed:break
        a=min((v for v in interior if d[v]&(d[v]-1)),
              key=lambda v:d[v].bit_count(),default=-1)
        if a<0:return True
        z=d[a]
        while z:
            b=z&-z;z-=b
            h=d.copy();h[a]=b
            if extend(h):return True
        return False
    ans=0
    for k,t in enumerate(traces):
        d={u:full for u in pos}
        for a,i in bd:
            d[a]&=1<<t[i]
            if not d[a]:break
        else:
            if extend(d):ans|=1<<k
    return ans

start=time.monotonic()
hist=Counter();nonbond=[];first=None;done=0
# Cache isomorphism by boundary positions and interior constraint graph.
cache={}
for sm,p,n in reps:
    if time.monotonic()-start>235:break
    for obj in cyclespace_patch(sm,p):
        if obj==("nonbond",):
            nonbond.append((sm,p));continue
        rim,ce,inside,L=obj
        bpos=[];i=0
        for j in ce:bpos.append(i%9);i+=L[j]
        uid={u:i for i,u in enumerate(rim)}
        for j in inside:
            for u in B[j]:uid.setdefault(u,len(uid))
        key=(tuple(bpos),tuple(sorted((min(uid[a],uid[b]),max(uid[a],uid[b]),L[j])
                            for j in inside for a,b in [B[j]])))
        if key not in cache:cache[key]=allowedtraces(*obj)
        mask=cache[key];hist[mask.bit_count()]+=1
        if mask.bit_count()!=30 and first is None:first=(sm,p,L,mask)
    done+=1
print("completed types",done,"/",len(reps),"nonbond types",len(nonbond),nonbond[:8],
      "distinct cached patches",len(cache),"trace-count histogram",sorted(hist.items()),
      "first nonuniversal (shore, boundary parity, lengths, trace mask)",first,
      "sec",round(time.monotonic()-start,1),flush=True)
```
