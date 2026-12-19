```python
from itertools import combinations as cb, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def adj(n, mask):
    g = [0]*n
    for b,(i,j) in enumerate(cb(range(n),2)):
        if mask >> b & 1:
            g[i] |= 1<<j
            g[j] |= 1<<i
    return tuple(g)

def mask(g):
    return sum(1<<b for b,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

def join(g,h,W):
    # Number the side first, then the outsiders, then the pivot.
    d,m = len(g),len(h)
    N = d+m+1
    A = (1<<d)-1
    t = list(g)+[x<<d for x in h]+[A]
    for i in range(d):
        t[i] |= 1<<(N-1)
    for j,w in enumerate(W):
        t[d+j] |= A^w
        for i in bits(A^w):
            t[i] |= 1<<(d+j)
    return tuple(t)

def clique_number(g):
    @lru_cache(None)
    def f(t):
        if not t: return 0
        b=t&-t
        return max(f(t^b),1+f((t^b)&g[b.bit_length()-1]))
    return f

def comp(g):
    A=(1<<len(g))-1
    return tuple(A^r^(1<<i) for i,r in enumerate(g))

base={11:[561797836310465,4464981310443393],12:[2428119340757182272]}
inner={11:[(608,(0,3,4,4,0,0)),(24588,(2,0,0,4,4,2)),
           (24588,(3,0,0,3,3,3)),(1731,(2,4,4,2,2,0)),
           (15768,(2,2,2,2,4,4))],
       12:[(512,(0,0,0,2,5)),(512,(0,0,0,3,4))]}

def inner_joins(g,h,w):
    d,m=len(g),len(h)
    A=(1<<d)-1
    rr,bb=clique_number(g),clique_number(comp(g))
    opts={s:[sum(1<<i for i in U) for U in cb(range(d),s)] for s in set(w)}
    order=sorted(range(m),key=lambda j:(-h[j].bit_count(),-w[j],j))
    checks=[[] for _ in order]
    for t in range(1,1<<m):
        U=tuple(bits(t))
        for red,k in [(True,4),(False,6)]:
            if len(U)<k and all(bool(h[i]>>j&1)==red for i,j in cb(U,2)):
                checks[max(order.index(j) for j in U)].append((red,k-len(U),U))
    twins=[]
    for i in range(d):
        for j in range(i+1,d):
            if (g[i]^g[j]) & ~((1<<i)|(1<<j)) == 0:
                twins.append((i,j))
    W=[0]*m
    def dfs(s,ties):
        if s==m:
            G=join(g,h,W)
            if max(r.bit_count() for r in G)<=d:
                yield G
            return
        j=order[s]
        for z in opts[w[j]]:
            if any(not(z>>i&1) and z>>k&1 for i,k in ties): continue
            W[j]=z
            for red,b,U in checks[s]:
                v=A
                for u in U:
                    v &= (A^W[u]) if red else W[u]
                if v.bit_count()>=b and (rr if red else bb)(v)>=b: break
            else:
                yield from dfs(s+1,[(i,k) for i,k in ties if (z>>i^z>>k)&1==0])
    yield from dfs(0,twins)

def signature(g):
    c=[r.bit_count() for r in g]
    for _ in range(3):
        q=[(c[i],tuple(sorted(c[j] for j in bits(r)))) for i,r in enumerate(g)]
        pal={x:k for k,x in enumerate(sorted(set(q)))}
        c=[pal[x] for x in q]
    return tuple(sorted(q))

def nxg(g):
    F=nx.Graph()
    F.add_nodes_from(range(len(g)))
    F.add_edges_from((i,j) for i,j in cb(range(len(g)),2) if g[i]>>j&1)
    return F

classes=defaultdict(list)
cores=[]
for d in (11,12):
    for bm in base[d]:
        for hm,w in inner[d]:
            initial=len(cores); ct=0
            for G in inner_joins(adj(d,bm),adj(len(w),hm),w):
                ct+=1
                sig=signature(G)
                F=nxg(G)
                if any(nx.is_isomorphic(F,Q) for Q in classes[sig]): continue
                classes[sig].append(F)
                cores.append(G)
            print("inner",d,bm,hm,w,"twin-reduced labelled",ct,
                  "new unordered cores",len(cores)-initial,flush=True)
print("95-edge cores",len(cores),"digest",
      sha256(str(sorted(map(mask,cores))).encode()).hexdigest(),flush=True)

# For each of the four maximal 213 profiles the nonisolated outsiders
# form K_{p,2}. Across each red pair the two weights sum to six.
# Its common red neighbours in the 18-side induce a (3,6)-avoider,
# hence have size <=12. Thus the two blue sets must be disjoint, and
# their union is exactly the complement of an admissible 12-side.
types=[(2,2,4),(2,3,3),(3,2,4),(4,2,4)] # p, left weight, right weight
patterns={(0,0,2,2,2,2),(0,2,2,2,3,3),(2,2,2,2,4,4)}
def possible_outer_degrees(G,v):
    U=((1<<len(G))-1)^G[v]^(1<<v)
    return tuple(sorted((G[i]&U).bit_count() for i in bits(U))) in patterns

def covers(G):
    full=(1<<18)-1
    good=[]
    for sub in cb(range(18),6):
        Z=sum(1<<i for i in sub); T=full^Z
        deg=[(G[i]&T).bit_count() for i in bits(T)]
        if sum(deg) not in (56,58) or max(deg)>5: continue
        if any(G[i]&G[j]&T for i in bits(T) for j in bits(G[i]&T) if j>i): continue
        good.append(Z)
    return good

def submasks(z,k):
    for U in cb(bits(z),k):
        yield sum(1<<i for i in U)

@lru_cache(None)
def hpattern(p):
    m=6
    g=[0]*m
    for i in range(p):
        for j in (p,p+1):
            g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)

def check_pivots(G):
    # Every degree-18 pivot of a maximal 213-edge colouring must have
    # one of the four profiles, not just the originally designated pivot.
    for v,row in enumerate(G):
        if row.bit_count()>18: return False
        if row.bit_count()!=18: continue
        if sum((G[i]&row).bit_count() for i in bits(row))!=190: return False
        U=((1<<25)-1)^row^(1<<v)
        deg=tuple(sorted((G[i]&U).bit_count() for i in bits(U)))
        if deg not in patterns: return False
        prof=sorted(((G[i]&U).bit_count(),18-(G[i]&row).bit_count()) for i in bits(U))
        if not any(prof==sorted([(2,wl)]*p+[(p,wr)]*2+[(0,0)]*(4-p))
                   for p,wl,wr in types): return False
    return True

counts=Counter(); corecounts=Counter(); survivors=[]; holehist=Counter()
for ci,G in enumerate(cores):
    holes=covers(G)
    holehist[len(holes)]+=1
    if not holes: continue
    need=0
    for i,row in enumerate(G):
        d=row.bit_count()
        if d>=12 or (d==11 and not possible_outer_degrees(G,i)):
            need |= 1<<i
    for p,wl,wr in types:
        typ=(p,wl,wr)
        nbr=defaultdict(set)
        for z in holes:
            for y in submasks(z,wr):
                nbr[y].add(z^y)
        # Enumerate unordered right-column pairs having a common left option.
        rev=defaultdict(list)
        for y in sorted(nbr):
            for x in nbr[y]: rev[x].append(y)
        yys={pair for ys in rev.values() for pair in cwr(ys,2)}
        hit=False
        for y,y2 in sorted(yys):
            xs=sorted(nbr[y]&nbr[y2])
            rem=need&~(y|y2)
            union=0
            for x in xs: union|=x
            if rem&~union or rem.bit_count()>p*wl: continue
            suffix=[0]*(len(xs)+1)
            for i in reversed(range(len(xs))): suffix[i]=suffix[i+1]|xs[i]
            def left(i,k,t,chosen):
                if t&~suffix[i] or t.bit_count()>k*wl: return
                if k==0:
                    if not t: yield chosen
                    return
                for j in range(i,len(xs)):
                    yield from left(j,k-1,t&~xs[j],chosen+(xs[j],))
            for X in left(0,p,rem,()):
                counts[typ,"covers"]+=1
                W=X+(y,y2)+(0,)*(4-p)
                F=join(G,hpattern(p),W)
                if not check_pivots(F): continue
                counts[typ,"all pivots"]+=1
                # A cross blue clique containing a side vertex uses
                # outsiders from only one nonisolated part.
                bk=clique_number(comp(G))
                ok=True
                for block in (X,(y,y2)):
                    for r in range(1,len(block)+1):
                        for U in cb(block,r):
                            t=(1<<18)-1
                            for u in U: t&=u
                            if bk(t)>=6-r: ok=False; break
                        if not ok: break
                    if not ok: break
                if not ok: continue
                counts[typ,"no blue K6"]+=1; hit=True
                if len(survivors)<12:
                    survivors.append((ci,typ,hex(mask(F))))
        corecounts[typ]+=int(hit)
print("12-hole count histogram",sorted(holehist.items()))
print("213 attachment counts",sorted(counts.items()))
print("cores admitting attachments",sorted(corecounts.items()))
print("unordered surviving examples (not ordered certificates)",survivors)
```
