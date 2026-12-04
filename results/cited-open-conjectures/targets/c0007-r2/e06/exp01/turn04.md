```python
from itertools import combinations as cb
from functools import lru_cache
from collections import Counter
import networkx as nx

def floor_red(n):
    return (n-4)*(n-5)//2 if n >= 6 else 0

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def adj(n, mask):
    g = [0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if mask >> k & 1:
            g[i] |= 1 << j
            g[j] |= 1 << i
    return tuple(g)

def graphmask(g):
    return sum(1 << k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i] >> j & 1)

def join(g,h,W):
    d,m = len(g),len(h)
    A = (1 << d)-1
    t = list(g)+[r << d for r in h]+[A]
    for i in range(d):
        t[i] |= 1 << (d+m)
    for j,w in enumerate(W):
        t[d+j] |= A ^ w
        for i in bits(A ^ w):
            t[i] |= 1 << (d+j)
    return tuple(t)

def cliques(g):
    for t in range(1,1 << len(g)):
        U = tuple(bits(t))
        if all(g[i] >> j & 1 for i,j in cb(U,2)):
            yield t

def admissible12(g):
    for u in cb(range(len(g)),12):
        t = sum(1 << i for i in u)
        ds = [(g[i]&t).bit_count() for i in u]
        if max(ds)>5 or sum(ds) not in (56,58): continue
        if any(g[i]&g[j]&t for i,j in cb(u,2) if g[i] >> j & 1): continue
        yield t

# The single d=11 core from turn 3, using the explicit cross solution
# from turn 2. Verify it has no admissible common 12-side.
cross = 18739548976715010081
W = [sum(1 << i for i in range(11) if cross >> (6*i+j) & 1) for j in range(6)]
G = join(adj(11,561797836310465),adj(6,24588),W)
holes = list(admissible12(G))
print("d=11 core",hex(graphmask(G)),"red edges",graphmask(G).bit_count(),
      "admissible 12-sides",holes,flush=True)
assert graphmask(G).bit_count()==95 and not holes

# In a d=12 core let T be its original 12-side and J its six remaining
# vertices. If another admissible 12-side meets J in Q, then every v in
# Q is red to at most five of its 12-|Q| vertices in T: those red
# neighbours must be independent. Check this without fixing T's order.
for q in [(0,0,0,2,5,0),(0,0,0,3,4,0)]:
    choices = [Q for Q in range(1,64)
               if all(12-Q.bit_count()-q[v]<=5 for v in bits(Q))]
    print("d=12 core blue weights into T",q,"possible alternative Q",choices,flush=True)
    assert not choices

@lru_cache(None)
def compositions(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in compositions(t-i,n-1))

@lru_cache(None)
def structures(m):
    out=[]
    for H in nx.graph_atlas_g():
        if len(H)!=m: continue
        H=nx.convert_node_labels_to_integers(H)
        g=tuple(sum(1<<j for j in H[i]) for i in range(m))
        sub=[]
        for t in range(1,1<<m):
            u=tuple(bits(t))
            h=sum((g[i]&t).bit_count() for i in u)//2
            if h<floor_red(len(u)+1): break
            sub.append((u,h))
        else:
            autos=tuple(tuple(p[i] for i in range(m)) for p in
                        nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            out.append((g,sub,autos))
    return out

@lru_cache(None)
def profiles(n,d,e,alo,ahi,saturated):
    m=n-d-1
    cap={1:d,2:12,3:5,4:0} if n==25 else {1:d,2:5,3:0}
    out=[]
    for g,sub,autos in structures(m):
        deg=tuple(x.bit_count() for x in g)
        h=sum(deg)//2
        req=[]
        for t in cliques(g):
            u=tuple(bits(t))
            if len(u) not in cap: break
            common=sum(all(g[i]>>v&1 for i in u) for v in range(m))
            req.append((u,d+common-cap[len(u)]))
        else:
            for a in range(alo,ahi+1):
                extra=d*(m+1)+a-h-e
                if extra<0: continue
                for z in compositions(extra,m):
                    w=tuple(x+y for x,y in zip(deg,z))
                    if max(w)>d or (saturated and any(w[i] and not deg[i] for i in range(m))): continue
                    if any(tuple(w[j] for j in p)<w for p in autos): continue
                    if any(sum(w[i] for i in u)<b for u,b in req): continue
                    if any(a+d*len(u)+hs-sum(w[i] for i in u) <
                           max(floor_red(d+len(u)),floor_red(d+len(u)+1)-d)
                           for u,hs in sub): continue
                    out.append((a,graphmask(g),w))
    return tuple(out)

p213=profiles(25,18,213,91,95,True)
for a,hm,w in p213:
    h=adj(6,hm)
    tight=[(i,j) for i,j in cb(range(6),2) if h[i]>>j&1 and w[i]+w[j]==6]
    covered=set(i for pair in tight for i in pair)
    assert a==95 and tight and all(i in covered or w[i]==0 for i in range(6))
    # Every tight pair has a triangle-free common red neighbourhood in A
    # of at least 18-6=12 vertices. It therefore has size exactly 12.
    # Since that 12-side is unique, neither endpoint sends blue into T.
    # The outer pivot is also red-complete to T. The seven blue edges
    # from T into the inner J are consequently the ENTIRE blue cut.
    t,bluecut=29,7
    outside_red=213-t-(12*13-bluecut)
    print("213 saturated profile",hm,w,"tight red pairs",tight,
          "forced red edges on 13",outside_red,"required",floor_red(13),flush=True)
    assert outside_red<floor_red(13)
print("213 profiles before isolate saturation:",
      profiles(25,18,213,91,95,False),flush=True)

# For 212 test a generalization of the same hereditary cut. Split the
# 18-side into an inner pivot's d red neighbours T and the rest J.
# This projection does not guess any ordering of T or of the outsiders.
# For outsider i, t_i counts blue edges to T and k_i=w_i-t_i to J.
@lru_cache(None)
def qtable(d,im,iw):
    m=len(iw)
    J=adj(m,im)+(0,)  # last is the inner pivot, blue to the other J vertices
    q=iw+(0,)
    jc=list(cliques(J))
    caps={1:18,2:12,3:5,4:0}
    table={}
    for Q in range(1<<len(J)):
        # Q is the part of J common-red to a particular outer red clique.
        js=len(J)-Q.bit_count()
        for r in range(1,5):
            bound=d
            for b in jc:
                if b&Q!=b: continue
                rr=r+b.bit_count()
                if rr>=5:
                    bound=-1; break
                bound=min(bound,caps[rr]+sum(q[v] for v in bits(b)))
            key=(r,js,Q.bit_count())
            table[key]=max(table.get(key,-1),bound)
    return tuple((r,js,nq,b) for (r,js,nq),b in table.items())

def consistent(e,d,inner,outer):
    base,im,iw=inner
    a,hm,w=outer
    H=adj(6,hm)
    jsize=18-d
    # e(T^c) = e - base - d*(25-d) + blue(T,T^c).
    required=base+d*(25-d)+floor_red(25-d)-e-sum(iw)
    if required>sum(w): return False
    tab=qtable(d,im,iw)
    caps={1:18,2:12,3:5,4:0}
    order=sorted(range(6),key=lambda i:(-H[i].bit_count(),-w[i],i))
    checks=[[] for _ in order]
    for b in cliques(H):
        u=tuple(bits(b)); r=len(u)
        common=sum(all(H[i]>>j&1 for i in u) for j in range(6))
        checks[max(order.index(i) for i in u)].append((u,r,caps[r]-common))
    t=[0]*6
    @lru_cache(None)
    def allowed(r,cap,st,sk,mk):
        # The common red part in T has size at least hmin; the union of
        # blue J-neighbourhoods has size between mk and sk.
        hmin=max(0,d-st)
        return any(rr==r and mk<=js<=sk and hmin+nq<=cap and hmin<=bound
                   for rr,js,nq,bound in tab)
    def dfs(s,missing):
        if missing>sum(w[i] for i in order[s:]): return False
        if s==6: return True
        i=order[s]
        for x in range(min(d,w[i]),max(0,w[i]-jsize)-1,-1):
            t[i]=x
            for u,r,cap in checks[s]:
                st=sum(t[j] for j in u)
                ks=[w[j]-t[j] for j in u]
                if not allowed(r,cap,st,sum(ks),max(ks)): break
            else:
                if dfs(s+1,missing-x): return True
        return False
    return dfs(0,required)

for e in (213,212):
    outer=profiles(25,18,e,91,95,True)
    surviving=[]; summary=Counter()
    for o in outer:
        a,hm,w=o
        per=Counter()
        for d,cap in ((11,26),(12,29)):
            inner=profiles(18,d,a,floor_red(d),cap,False)
            for s in inner:
                summary[a,d,"tested"]+=1
                if consistent(e,d,s,o):
                    summary[a,d,"passed"]+=1
                    per[d]+=1
        if per: surviving.append((o,dict(per)))
    print("e",e,"outer counts by a",dict(Counter(o[0] for o in outer)),
          "nested projection counts",sorted(summary.items()),flush=True)
    print("outer profiles passing projection (not colourings)",len(surviving),surviving,flush=True)
```
