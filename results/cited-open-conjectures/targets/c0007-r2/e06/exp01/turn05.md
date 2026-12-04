```python
from itertools import combinations as cb
from functools import lru_cache
from collections import Counter
from hashlib import sha256
import networkx as nx

def floor_red(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def adj(n,m):
    r=[0]*n
    for b,(i,j) in enumerate(cb(range(n),2)):
        if m>>b&1:
            r[i]|=1<<j
            r[j]|=1<<i
    return tuple(r)

def mask(g):
    return sum(1<<b for b,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

@lru_cache(None)
def comps(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

def outer212():
    out=[]
    for H in nx.graph_atlas_g():
        if len(H)!=6: continue
        H=nx.convert_node_labels_to_integers(H)
        g=tuple(sum(1<<j for j in H[i]) for i in range(6))
        h=H.number_of_edges()
        sub=[]; req=[]
        for t in range(1,64):
            u=tuple(bits(t)); k=len(u)
            b=sum((g[i]&t).bit_count() for i in u)//2
            if b<floor_red(k+1): break
            sub.append((u,b))
            if b==k*(k-1)//2:
                if k>=5: break
                common=sum(all(g[i]>>j&1 for i in u) for j in range(6))
                req.append((u,18+common-(0,18,12,5,0)[k]))
        else:
            autos=[tuple(p[i] for i in range(6)) for p in
                   nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
            for a in range(91,96):
                z=126+a-h-212
                if z<0: continue
                for extra in comps(z,6):
                    w=tuple(g[i].bit_count()+extra[i] for i in range(6))
                    if any(w[i] and not g[i] for i in range(6)): continue
                    if any(tuple(w[i] for i in p)<w for p in autos): continue
                    if any(sum(w[i] for i in u)<lower for u,lower in req): continue
                    if any(a+18*len(u)+b-sum(w[i] for i in u) <
                           max(floor_red(18+len(u)),floor_red(19+len(u))-18)
                           for u,b in sub): continue
                    out.append((a,mask(g),w))
    return out

profiles=outer212()
assert Counter(a for a,_,_ in profiles)=={94:4,95:31}
tightless=[]
for a,hm,w in profiles:
    H=adj(6,hm)
    if not any(w[i]+w[j]==6 and H[i]>>j&1 for i,j in cb(range(6),2)):
        tightless.append((a,hm,w))
print("212 profiles with no tight edge",tightless,flush=True)

# For a=95, an 18-side with a tight outer edge must have a unique
# triangle-free 12-side T. In its six-vertex complement J the only
# red edge is 0--1; the blue weights toward T are (2,5) or (3,4).
# Entries 2..5 of J can be freely permuted in this projection.
P6=list(cb(range(6),2))
def projection(hm,w,jw):
    H=adj(6,hm)
    redpairs=[(i,j) for i,j in P6 if H[i]>>j&1]
    tight={(i,j) for i,j in redpairs if w[i]+w[j]==6}
    if not tight: return
    covered=set(i for p in tight for i in p)
    # A variable is the six-bit blue set in J; its remaining blue
    # neighbours are in T. Tight partners have complementary J sets.
    dom=[[v for v in range(64) if v.bit_count()<=w[i]
          and (i not in covered or v.bit_count()==w[i])] for i in range(6)]
    autos=tuple(tuple(p[i] for i in range(6)) for p in
                nx.algorithms.isomorphism.GraphMatcher(
                    nx.from_graph6_bytes(nx.to_graph6_bytes(nx.empty_graph(0),header=False).strip()),
                    nx.empty_graph(0)).isomorphisms_iter()) if False else ()
    from itertools import permutations
    jautos=[tuple(range(2))+p for p in permutations(range(2,6))]
    images=[[sum(1<<p[j] for j in bits(v)) for v in range(64)] for p in jautos]
    order=[]
    while len(order)<6:
        def score(i):
            n=sum(tuple(sorted((i,j))) in tight for j in order)
            return (-n,-sum(i in p for p in tight),len(dom[i]),i)
        order.append(min((i for i in range(6) if i not in order),key=score))
    W=[0]*6
    def search(s,stabs):
        if s==6:
            yield tuple(W); return
        i=order[s]
        for v in dom[i]:
            if any(im[v]<v for im in stabs): continue
            t=w[i]-v.bit_count()
            for j in order[:s]:
                pair=tuple(sorted((i,j)))
                if pair not in redpairs: continue
                if pair in tight and v^W[j]!=63: break
                # Every red outer pair has at most 12 common red
                # neighbours. If its union in the 18-side has size
                # exactly 6, that union must be J, by uniqueness.
                tj=w[j]-W[j].bit_count()
                u=(v|W[j]).bit_count()+t+tj
                if u<6 or (u==6 and (t or tj)): break
            else:
                W[i]=v
                yield from search(s+1,[im for im in stabs if im[v]==v])
    yield from search(0,images)

# X = J, six outer vertices, outer pivot. The pivot is red to all J
# and all T, and blue to all six outer vertices. Construct and check
# every induced density involving X alone or all of T plus part of X.
def outside(hm,W):
    g=[2,1,0,0,0,0]+[v<<6 for v in adj(6,hm)]+[63]
    for j in range(6): g[j]|=1<<12
    for i,v in enumerate(W):
        g[6+i]|=63^v
        for j in bits(63^v): g[j]|=1<<(6+i)
    return tuple(g)

sizes=[x.bit_count() for x in range(8192)]
def check(hm,w,jw,W):
    q=jw+tuple(w[i]-W[i].bit_count() for i in range(6))+(0,)
    g=outside(hm,W)
    if any(12-q[i]+g[i].bit_count()>18 for i in range(13)): return "degree"
    if sum(g[i].bit_count() for i in range(13))//2<floor_red(13): return "13-cut"
    # If r outside vertices form a red clique, the common red
    # neighbourhood in T has size >=12-sum q_i. For r=3 that set
    # must be independent in red (size <=5); for r=4 it is empty.
    def walk(t,r,qq,common):
        while t:
            b=t&-t; t^=b; i=b.bit_length()-1
            R=r+1; z=qq+q[i]; c=common&g[i]
            if R>=5 or max(0,12-z)+c.bit_count()>(0,18,12,5,0)[R]:
                return False
            if not walk(t&g[i],R,z,c): return False
        return True
    if not walk(8191,0,0,8191): return "red common neighbourhood"
    er=[0]*8192; qw=[0]*8192
    for x in range(1,8192):
        b=x&-x; i=b.bit_length()-1; y=x^b; k=sizes[x]
        er[x]=er[y]+(y&g[i]).bit_count()
        qw[x]=qw[y]+q[i]
        if er[x]<floor_red(k) or 29+12*k-qw[x]+er[x]<floor_red(12+k):
            return "subset cut"
    return "passed"

tot=Counter(); passing=[]; short=[]
for a,hm,w in profiles:
    if a!=95: continue
    H=adj(6,hm)
    if not any(H[i]>>j&1 and w[i]+w[j]==6 for i,j in P6): continue
    prof=Counter()
    for W in projection(hm,w,None):
        for jw in [(2,5,0,0,0,0),(3,4,0,0,0,0)]:
            k=check(hm,w,jw,W); prof[k]+=1
            if k=="passed": passing.append((hm,w,jw[:2],W))
    tot.update(prof)
    if prof["passed"]: short.append((hm,w,prof["passed"]))
print("212 a=95 unique-T projection counts",dict(tot),flush=True)
print("passing profiles",short,"projection examples",passing[:8],
      "digest",sha256(str(sorted(passing)).encode()).hexdigest(),flush=True)

# Treat a=94 without assuming a unique T. Root at one tight outer
# pair. The two endpoints are red to T and partition J by their blue
# sets. Classify J and its weights q to T. This enumeration makes
# no assumption that T is the red neighbourhood of an inner pivot.
def jsides(a):
    keep=[]
    for H in nx.graph_atlas_g():
        if len(H)!=6: continue
        H=nx.convert_node_labels_to_integers(H)
        g=tuple(sum(1<<j for j in H[i]) for i in range(6))
        h=H.number_of_edges()
        autos=[tuple(p[i] for i in range(6)) for p in
               nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
        req=[]; sub=[]
        for t in range(1,64):
            u=tuple(bits(t)); k=len(u); b=sum((g[i]&t).bit_count() for i in u)//2
            if b<floor_red(k): break
            sub.append((u,b))
            if b!=k*(k-1)//2: continue
            if k>=4: break
            common=sum(all(g[i]>>j&1 for i in u) for j in range(6))
            req.append((u,12+common-(0,12,5,0)[k]))
        else:
            for base in (28,29):
                slack=base+72-h-a
                if slack<0: continue
                for ex in comps(slack,6):
                    q=tuple(g[i].bit_count()+ex[i] for i in range(6))
                    if max(q)>12 or any(tuple(q[i] for i in p)<q for p in autos): continue
                    if any(sum(q[i] for i in u)<b for u,b in req): continue
                    if any(base+12*len(u)+b-sum(q[i] for i in u)<floor_red(12+len(u))
                           for u,b in sub): continue
                    # A different 12-side replacing k old vertices
                    # with Q in J would induce a triangle-free graph
                    # of maximum degree 5 on its new 12 vertices.
                    alt=[]
                    for t in range(1,64):
                        k=t.bit_count()
                        if any(12-k-q[i]+(g[i]&t).bit_count()>5 for i in bits(t)): continue
                        if any(g[i]&g[j]&t for i,j in cb(bits(t),2) if g[i]>>j&1): continue
                        if any(q[i]+q[j]<12-k for i,j in cb(bits(t),2) if g[i]>>j&1): continue
                        alt.append(t)
                    keep.append((base,mask(g),q,tuple(alt)))
    return keep

for a in (95,94):
    js=jsides(a)
    out=Counter()
    for base,hm,q,alt in js:
        # If T is unique, every endpoint of every tight outer pair
        # misses T entirely. All four a=94 profiles have only these
        # endpoints and zero-weight isolates.
        outside_red=212-base-156+sum(q)
        out[base,"alternative possible" if alt else
            ("unique, 13-cut fails" if outside_red<36 else "unique, 13-cut passes")]+=1
    print("a",a,"rooted 12+6 profiles",len(js),"by class",dict(out),
          "alternative examples",[p for p in js if p[3]][:5],flush=True)
```
