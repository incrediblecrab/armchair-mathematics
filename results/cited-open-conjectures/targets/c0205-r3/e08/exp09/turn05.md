```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np

def mask(xs):
    return sum(1 << x for x in xs)

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def canon(adj,col):
    def rec(x,p):
        return col[x],tuple(sorted(rec(y,x) for y in adj[x] if y!=p))
    return min(rec(x,-1) for x in range(len(adj)))

species={}
for n in range(1,10):
    for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        adj=tuple(tuple(g[x]) for x in range(n))
        parity=nx.single_source_shortest_path_length(g,0)
        leaves=sum(len(a)==1 for a in adj)
        for flip in range(2):
            A=[x for x in range(n) if parity[x]%2==flip]
            B=[x for x in range(n) if x not in A]
            for i,j in product(range(min(2,len(A))+1),range(min(1,len(B))+1)):
                if n+i+j+leaves>11: continue
                for a,b in product(combinations(A,i),combinations(B,j)):
                    col=tuple((int(x in B),1+int(x in a+b)) for x in range(n))
                    species.setdefault(canon(adj,col),(adj,col,(len(A),len(B),i,j)))

bins=defaultdict(list)
for i,s in enumerate(species.values()): bins[s[2]].append((i,s))
keys=sorted(bins)
goal=(7,8,2,1)
delta=(1,1,1,1,1,2,2,1,1,1,1,1,1,1,2)
def forests():
    for i,k in enumerate(keys):
        for l in keys[i:]:
            m=tuple(g-x-y for g,x,y in zip(goal,k,l))
            if m<l or m not in bins: continue
            for (p,s),(q,t),(r,u) in product(bins[k],bins[l],bins[m]):
                if (k==l and p>q) or (l==m and q>r): continue
                adj=[]; C=[]; comps=[]
                for a,col,_ in (s,t,u):
                    z=len(C); C.extend(col); comps.append(range(z,len(C)))
                    adj.extend(tuple(z+y for y in nb) for nb in a)
                lower=[int(len(a)==1) for a in adj]
                for x,nb in enumerate(adj):
                    if len(nb)!=1: continue
                    side,d=C[x]
                    for w in [-1]+[y for y in range(15) if C[y][0]!=side and y!=nb[0]]:
                        slots=3+d-(w!=-1)
                        if sum(y!=x and C[y][0]==side and (not adj[y] or adj[y]==(w,))
                               and 3+C[y][1]-len(adj[y])<=slots for y in range(15))>=d+1: break
                    else: lower[x]=2
                if any(sum(C[x][1]+lower[x] for x in R)>11 for R in comps): continue
                order=sorted(range(15),key=lambda x:(C[x],len(adj[x]),x))
                assert tuple(C[x][1] for x in order)==delta
                yield (tuple(tuple(sorted(order.index(y) for y in adj[x])) for x in order),
                       tuple(lower[x] for x in order))

def local(n):
    N=(1<<n)-1
    U=[]; W=[]; Z=[]
    for z in range(3):
        for I in combinations(range(n),z):
            s=mask(I); w=N^s
            while True:
                U.append(N^s^w); W.append(w); Z.append(z)
                if not w: break
                w=(w-1)&(N^s)
    U,W,Z=(np.array(a,dtype=np.int32) for a in (U,W,Z))
    pop=np.array([i.bit_count() for i in range(N+1)],dtype=np.int16)
    cap=np.empty((N+1,len(U)),dtype=np.int8)
    for X in range(N+1):
        xu=pop[U&X]
        upper=np.zeros(len(U),dtype=np.int16); unmet=upper.copy()
        for j in range(n):
            num=X.bit_count()-((X>>j)&1)-((W>>j)&1)*xu
            upper+=np.minimum(3,num).astype(np.int16)
            unmet+=np.maximum(0,2-num).astype(np.int16)
        cap[X]=np.minimum(upper,3*n-3-unmet)
    return U,W,Z,cap
loc={n:local(n) for n in (7,8)}
ia=[]; ib=[]
for z in range(3):
    ai=np.flatnonzero(loc[7][2]==z); bi=np.flatnonzero(loc[8][2]==2-z)
    ia.append(np.repeat(ai,len(bi))); ib.append(np.tile(bi,len(ai)))
ia,ib=np.concatenate(ia),np.concatenate(ib)
gu=loc[7][1][ia]|(loc[8][0][ib]<<7); gw=loc[7][0][ia]|(loc[8][1][ib]<<7)
pop=np.array([i.bit_count() for i in range(32768)],np.int8)
keep=(pop[gu]>=2)&(pop[gw]>=2)
ia,ib,gu,gw=(a[keep] for a in (ia,ib,gu,gw))
ub=[packed((gu>>x)&1) for x in range(15)]
wb=[packed((gw>>x)&1) for x in range(15)]
cross={(x,y):ub[x]&wb[y] for x in range(7,15) for y in range(7)}
ucap=[packed(pop[gu]>=i) for i in range(16)]
wcap=[packed(pop[gw]>=i) for i in range(16)]
allcuts=(1<<len(gu))-1

def skeletons(n):
    high=(5,6) if n==7 else (7,)
    low=tuple(i for i in range(n) if i not in high)
    for ends in permutations(low,len(high)):
        rem=tuple(x for x in low if x not in ends)
        for t in combinations(rem,3):
            if n==8 and t[0]!=rem[0]: continue
            r=tuple(x for x in rem if x not in t)
            for x in t:
                for y in r or (None,):
                    yield (tuple(zip(high,ends))+tuple((x,j) for j in t if j!=x)
                           +tuple((y,j) for j in r if j!=y))
sn={}; permits={}
for n in (7,8):
    u,w=loc[n][:2]
    sn[n]=[]; compat=[]
    for tree in skeletons(n):
        nb=[0]*n; ok=np.ones(len(u),dtype=bool)
        for x,y in tree:
            nb[x]|=1<<y; nb[y]|=1<<x
            ok &= ((((u>>x)&(w>>y))|((u>>y)&(w>>x)))&1)==0
        sn[n].append(tuple(nb)); compat.append(ok)
    permits[n]=[packed(row) for row in np.array(compat).T]

@lru_cache(maxsize=256)
def initial(n,ell):
    active=mask(j for j,nb in enumerate(sn[n]) if all(a.bit_count()<=b for a,b in zip(nb,ell)))
    sums=[0]
    for v in ell: sums += [i+v for i in sums]
    possible=(np.array(sums,dtype=np.int8)[:,None]<=loc[n][3]).all(axis=0)
    possible &= np.array([bool(t&active) for t in permits[n]])
    return active,packed(possible[ia if n==7 else ib])

def branch(adj,x,y):
    seen={x,y}; Q=[x]
    for u in Q:
        for v in adj[u]:
            if v not in seen:
                seen.add(v); Q.append(v)
    return Q

def domains(adj,lower):
    ell=tuple(3+d-len(a) for d,a in zip(delta,adj))
    a,da=initial(7,ell[:7]); b,db=initial(8,ell[7:])
    H=[(x,y) for x in range(7,15) for y in adj[x]]
    pre=[da&db]
    for e in H: pre.append(pre[-1]&~cross[e])
    post=allcuts; domains=[None]*12
    for j in reversed(range(12)):
        x,y=H[j]
        l=1+sum(delta[v]+lower[v] for v in branch(adj,x,y))
        r=1+sum(delta[v]+lower[v] for v in branch(adj,y,x))
        t=pre[j]&post&cross[x,y]&ucap[l]&wcap[r]
        if not t: return None
        post &= ~cross[x,y]
        domains[j]=t
    D=[]
    for t in domains:
        ix=np.flatnonzero(np.unpackbits(
            np.frombuffer(t.to_bytes((t.bit_length()+7)//8,"little"),dtype=np.uint8),
            bitorder="little"))
        D.append(list(zip(gu[ix].tolist(),gw[ix].tolist(),ia[ix].tolist(),ib[ix].tolist())))
    return ell,H,D,[a,b]

N=32768
without=[packed(((np.arange(N)>>x)&1)==0) for x in range(15)]
@lru_cache(maxsize=8192)
def disjoint(m):
    if not m: return (1<<N)-1
    b=m&-m
    return without[b.bit_length()-1]&disjoint(m-b)

def supported(groups):
    out=[]
    for j,g in enumerate(groups):
        reachable=1
        for other in sorted(groups[:j]+groups[j+1:],key=len):
            nxt=0
            for m in other: nxt|=(reachable&disjoint(m))<<m
            reachable=nxt
            if not reachable: break
        out.append({m for m in g if reachable&disjoint(m)})
    return out

@lru_cache(maxsize=2048)
def reserves(n,i,d,active):
    pool={}
    for js in combinations([j for j in range(n) if j!=i],d):
        m=mask(js)
        s=mask(k for k,nb in enumerate(sn[n]) if nb[i]&~m==0)&active
        if s: pool[m<<(0 if n==7 else 7)]=s
    return pool

def prune(ell,H,D,active):
    incident=[[j for j,e in enumerate(H) if x in e] for x in range(15)]
    rounds=0
    while True:
        before=(sum(map(len,D)),tuple(active))
        rounds+=1
        for side,n in enumerate((7,8)):
            f=2+side
            for dom in D:
                union=0
                for p in {row[f] for row in dom}: union|=permits[n][p]
                active[side]&=union
            if not active[side]: return "no shared class skeleton",rounds
            for j,dom in enumerate(D):
                D[j]=[row for row in dom if permits[n][row[f]]&active[side]]
                if not D[j]: return "incompatible class skeletons",rounds
        for x,edges in enumerate(incident):
            side=int(x>=7); n=7+side; i=x-7*side
            pool=reserves(n,i,ell[x],active[side])
            groups=[{row[side] for row in D[j]} for j in edges]+[set(pool)]
            ok=supported(groups)
            if not ok[-1]: return "no simultaneous star and light neighbors",rounds
            a=0
            for m in ok[-1]: a|=pool[m]
            active[side]&=a
            for j,valid in zip(edges,ok):
                D[j]=[row for row in D[j] if row[side] in valid]
                assert D[j]
        if (sum(map(len,D)),tuple(active))==before: return "survives",rounds

stats=Counter(); rounds=Counter(); survivors=[]
for adj,lower in forests():
    stats["input"]+=1
    tup=domains(adj,lower)
    if tup is None: continue
    stats["domains"]+=1
    ell,H,D,active=tup
    reason,k=prune(*tup)
    stats[reason]+=1; rounds[reason,k]+=1
    if reason=="survives":
        survivors.append((format(mask((x-7)*7+y for x,y in H),"014x"),
                          mask(x for x in range(15) if lower[x]==2),
                          min(map(len,D)),sum(map(len,D))))
assert stats["input"]==906 and stats["domains"]==102
print("q=3,h=12; filtering counts",dict(stats),"rounds",dict(sorted(rounds.items())))
print("survivors (56-bit B->A matrix hexadecimal, slack>=2 flags, min/sum domain sizes)",survivors)
```
