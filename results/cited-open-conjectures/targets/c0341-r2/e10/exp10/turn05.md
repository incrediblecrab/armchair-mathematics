```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import reduce
from fractions import Fraction
from math import gcd, prod
from time import monotonic
import networkx as nx
import numpy as np

def edge(u,v):
    return min(u,v),max(u,v)

def canon(p):
    return min(tuple(a[i:]+a[:i]) for a in (p,p[::-1]) for i in range(len(p)))

faces=[]
for s in (0,1):
    ps=[list(range(38))]
    for i in (1,2,3):
        x=(-i+s)%38
        y=(x+9*i+1)%38
        p,=[p for p in ps if x in p and y in p]
        ps.remove(p)
        a,b=sorted((p.index(x),p.index(y)))
        ps.extend([p[a:b+1],p[b:]+p[:a+1]])
    faces.extend(ps if not s else [p[::-1] for p in ps])
faces.sort(key=canon)
own=defaultdict(list)
for i,p in enumerate(faces):
    for j in range(len(p)):
        own[edge(p[j-1],p[j])].append(i)
D=nx.Graph()
for ed,(i,j) in sorted(own.items()):
    D.add_edge(i,j,primal=ed)

def setup(pair):
    path=nx.shortest_path(D,*pair)
    neg={D[x][y]["primal"] for x,y in zip(path,path[1:])}
    H=nx.Graph()
    for x,y in own:
        for s in (0,1):
            H.add_edge(x+38*s,y+38*(s^((x,y) in neg)))
    core=sorted(v for v in H if H.degree(v)!=2)
    ix={v:i for i,v in enumerate(core)}
    K=nx.Graph()
    K.add_nodes_from(range(len(core)))
    seg=[]
    for u in core:
        for t in H[u]:
            p=[u,t]
            while p[-1] not in ix:
                p.append(next(x for x in H[p[-1]] if x!=p[-2]))
            if u<p[-1]:
                a,b=ix[u],ix[p[-1]]
                assert not K.has_edge(a,b) and len(p)%2==0
                K.add_edge(a,b,length=len(p)-1)
                seg.append((a,b,p))
    seg.sort()
    assert sum(len(p)-1 for _,_,p in seg)==88
    return K,seg,core,neg

types=[]
for pair in combinations(range(8),2):
    K,seg,core,neg=setup(pair)
    for ps,J,*_ in types:
        if nx.is_isomorphic(K,J,edge_match=lambda a,b:a["length"]==b["length"]):
            ps.append(pair)
            break
    else:
        types.append(([pair],K,seg,core,neg))
print("verified length-preserving cover isomorphism classes:",[t[0] for t in types],flush=True)

def subs(m):
    s=m
    while True:
        yield s
        if not s: break
        s=(s-1)&m

def bitset(v):
    b=bytearray((len(v)+7)//8)
    for i,t in enumerate(v):
        if t: b[i//8]|=1<<(i%8)
    return int.from_bytes(b,"little")

def facets(K,seg):
    n=len(K)
    direct=nx.Graph()
    direct.add_nodes_from(K)
    direct.add_edges_from((a,b) for a,b,p in seg if len(p)==2)
    hard=[(1<<u)|(1<<v) for u,v in direct.edges]
    sm=[(1<<a)|(1<<b) for a,b,p in seg if len(p)>2]
    hlen=[(len(p)-2)//2 for a,b,p in seg if len(p)>2]
    _,T=nx.approximation.treewidth_min_fill_in(K)
    bags=[sum(1<<i for i in b) for b in T if not any(b<c for c in T)]
    bs=[sorted(t for t in subs(b) if not any(t&m==m for m in hard)) for b in bags]
    mon=sorted(set().union(*bs))
    cols=mon+[-1-j for j in range(len(sm))]
    idx={m:i for i,m in enumerate(cols)}
    states=[0]
    for v in range(n):
        nei=sum(1<<i for i in direct[v])
        states += [s|(1<<v) for s in states if not s&nei]
    N=len(states)
    finite=(1<<N)-1
    full=(1<<(N+len(sm)))-1
    rows={}
    def row(coeff):
        r=[0]*len(cols)
        for m,v in coeff.items(): r[idx[m]]=v
        return tuple(r)
    for b,S in zip(bags,bs):
        for s in S:
            r=row({t:(-1)**((t^s).bit_count()) for t in S if t&s==s})
            rows[r]=full^bitset([(t&b)==s for t in states])
    for j,m in enumerate(sm):
        rows[row({-1-j:1,m:-1})]=full^(1<<(N+j))
    def maximal(items):
        kept=[]
        for z,r in sorted(items,key=lambda t:-t[0].bit_count()):
            if not any(z&h==z for h in kept):
                kept.append(z)
                yield z,r
    rows={r:z for z,r in maximal((z,r) for r,z in rows.items())}
    free={idx[m] for m in mon if m.bit_count()>1}
    dim=len(cols)-1
    while free:
        def score(j):
            p=sum(r[j]>0 for r in rows)
            q=sum(r[j]<0 for r in rows)
            return p*q-p-q,j
        j=min(free,key=score)
        free.remove(j)
        pos=[(r,z) for r,z in rows.items() if r[j]>0]
        neg=[(r,z) for r,z in rows.items() if r[j]<0]
        if len(pos)>len(neg): pos,neg=neg,pos
        out={z:r for r,z in rows.items() if r[j]==0}
        for p,z in pos:
            # A new facet needs a ridge of the old polyhedron, hence at least
            # dim-1 tight point/ray generators. Drop contained faces locally.
            local={}
            for q,h in neg:
                t=z&h
                if t&finite and t.bit_count()>=dim-1 and t not in out:
                    local[t]=q
            for t,q in maximal(local.items()):
                x,y=abs(q[j]),abs(p[j])
                g=gcd(x,y)
                x//=g
                y//=g
                r=tuple(x*a+y*b for a,b in zip(p,q))
                g=reduce(gcd,r,0)
                if g>1: r=tuple(a//g for a in r)
                out[t]=r
        rows={r:z for z,r in maximal(out.items())}
        dim-=1
    ans=[]
    for r in rows:
        w=[-r[idx[1<<v]] for v in range(n)]
        h=[r[idx[-1-j]] for j in range(len(sm))]
        if min(w+h)<0: continue
        if any(c>min(w[i] for i in range(n) if m>>i&1) for c,m in zip(h,sm)): continue
        M=r[idx[0]]+sum(a*b for a,b in zip(h,hlen))
        W=sum(w)+2*sum(a*b for a,b in zip(h,hlen))
        if not W or 11*(5*W-11*M)<-W: continue
        it=iter(h)
        cost=[min(w[a],w[b]) if len(p)==2 else next(it) for a,b,p in seg]
        ans.append((w,h,W,M,cost))
    return ans,states

def repair_masks(K,seg):
    cycles=set()
    ids={edge(a,b):i for i,(a,b,p) in enumerate(seg)}
    for root in K:
        def visit(p,L,F):
            for v,attr in K[p[-1]].items():
                d=L+attr["length"]
                if d>11: continue
                j=ids[edge(p[-1],v)]
                if v==root and len(p)>=3 and d%2:
                    assert d==11
                    cycles.add(F|(1<<j))
                elif v>root and v not in p:
                    visit(p+[v],d,F|(1<<j))
        visit([root],0,0)
    return sorted(cycles)

def enumrep(rows,n):
    masks=[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(n)]
    def bits(m):
        while m:
            t=m&-m
            yield t
            m^=t
    def dfs(left,avail,ch,once,twice):
        if not left:
            yield ch
            return
        cand=min((rows[t.bit_length()-1]&avail for t in bits(left)),key=int.bit_count)
        for t in bits(cand):
            avail^=t
            j=t.bit_length()-1
            q=masks[j]
            nxt=ch+(j,)
            dup=twice|(once&q)
            if all(masks[g]&~dup for g in nxt):
                yield from dfs(left&~q,avail,nxt,once|q,dup)
    yield from dfs((1<<len(rows))-1,(1<<n)-1,(),0,0)

def price(K,seg,fac):
    rows=repair_masks(K,seg)
    lens=[len(p)-1 for a,b,p in seg]
    cost=np.array([f[-1]+[0] for f in fac],dtype=np.int32).T.copy()
    lim=int(cost.sum(axis=0).max())
    floor=Fraction(-1,11)
    vals=[[max(floor,Fraction(5*W-11*M-c,W)) for c in range(lim+1)] for _,_,W,M,_ in fac]
    levels=sorted(set().union(*map(set,vals)))
    lut=np.array([[levels.index(x) for x in v] for v in vals],dtype=np.int32)
    col=np.arange(len(fac))
    hist=Counter()
    best=None
    example=None
    def batch(B):
        nonlocal best,example
        size=max(map(len,B))
        ix=np.array([list(f)+[len(seg)]*(size-len(f)) for f in B])
        C=cost[ix[:,0]].copy()
        for k in range(1,size): C+=cost[ix[:,k]]
        score=lut[col[None,:],C]
        rank=score.max(axis=1)
        for f,r in zip(B,rank):
            hist[levels[r]]+=prod(lens[j] for j in f)
        pos=int(rank.argmax())
        r=int(rank[pos])
        if best is None or levels[r]>best:
            best=levels[r]
            for j in np.flatnonzero(score[pos]==r):
                w,h,W,M,_=fac[j]
                c=int(C[pos,j])
                if Fraction(5*W-11*M-c,W)==best:
                    example=B[pos],w,h,W,M,c
                    break
            else:
                raise AssertionError("private 11-cycle facet missing")
    B=[]
    nb=0
    for f in enumrep(rows,len(seg)):
        B.append(f)
        nb+=1
        if len(B)==256:
            batch(B)
            B=[]
    if B: batch(B)
    return nb,hist,example

total=Counter()
winner=None
for ps,K,seg,core,neg in types:
    start=monotonic()
    fac,states=facets(K,seg)
    nb,hist,ex=price(K,seg,fac)
    f,w,h,W,M,c=ex
    # Independent exact check of the winning seed MWIS, for this type.
    long=[(a,b,(len(p)-2)//2) for a,b,p in seg if len(p)>2]
    assert M==max(sum(w[i] for i in range(len(K)) if s>>i&1)
                  +sum(hj*(q-int(bool(s>>a&1) and bool(s>>b&1)))
                       for hj,(a,b,q) in zip(h,long)) for s in states)
    for v,k in hist.items(): total[v]+=k*len(ps)
    print(ps[0],"multiplicity",len(ps),"facets priced",len(fac),"segment sets",nb,
          "physical sets",sum(hist.values()),"best",max(hist),"count attaining",hist[max(hist)],
          "distinct optima",len(hist),"seconds",round(monotonic()-start,2),flush=True)
    if winner is None or max(hist)>winner:
        winner=max(hist)
        print("best witness",ps[0],"swap",sorted(neg),"repair",
              [edge(seg[j][2][0],seg[j][2][1]) for j in f],
              "nonzero seed weights",
              sorted([(v,x) for v,x in zip(core,w) if x]+
                     [(v,x) for p,x in zip([p for a,b,p in seg if len(p)>2],h)
                      for v in p[1:-1] if x]),"W,M,C",W,M,c,flush=True)
print("global exact optimum histogram (physical sets, all pairs):",
      [(str(v),k) for v,k in sorted(total.items(),reverse=True)],"total",sum(total.values()))
```
