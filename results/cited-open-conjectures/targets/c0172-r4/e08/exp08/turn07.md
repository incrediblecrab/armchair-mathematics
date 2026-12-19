```python
import itertools
from functools import lru_cache
import networkx as nx
import numpy as np

# Allow spoke length to change around the SAME ring. H and the small fans
# use (1,1); I and L can use (1,1), (1,2), (2,1), or (2,2).
L = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok, emb = nx.check_planarity(L)
assert ok
rimL = list(emb.neighbors_cw_order(4))
L.remove_node(4)
faces = {
    "HP":[(0,1,2),(0,2,3)],
    "LR":[(0,1,3),(1,2,3)],
    "W":[(0,1,4),(1,2,4),(2,3,4),(3,0,4)],
    "I":[f for i in range(5) for f in
         [(i,(i+1)%5,5+i),(i,5+i,5+(i-1)%5),(10,5+i,5+(i+1)%5)]]
}
def graph(name,mask=0):
    g=nx.Graph()
    for f in faces[name]: g.add_edges_from(itertools.combinations(f,2))
    for j,f in enumerate(faces[name]):
        if mask>>j&1:
            v=max(g)+1
            g.add_edges_from((v,u) for u in f)
    return g

pc=np.array([i.bit_count() for i in range(16)],np.uint8)
cap=np.where(pc>=3,15,np.arange(16)).astype(np.uint8)
ms=[m for m in range(1,16) if cap[m]==m]
def states(w,proper):
    out=[]
    for x in range(int(proper),4):
        for a in ms:
            if not a&1: continue
            if w==1:
                out.append(((x,),(a,)))
            else:
                for y in range(4):
                    if proper and x==y or not a&(1<<y): continue
                    out.extend(((x,y),(a,b)) for b in ms if b&(1<<x))
    return out

S={w:states(w,True) for w in (1,2)}
idS={w:{s:i for i,s in enumerate(S[w])} for w in S}
long=S[2]
def proj(s,w):
    if w==2:return s
    x=s[0][0]
    return ((x,),(1|(1<<x),))
def match(s,t):
    return s[0]==t[0] and all((a|b).bit_count()>=3 for a,b in zip(s[1],t[1]))
def promise(s,t):
    return s[0]==t[0] and all(a==15 or a&b==b for a,b in zip(s[1],t[1]))
K={w:np.array([[match(proj(s,w),t) for t in S[w]] for s in long],np.int64) for w in S}
P={w:np.array([[promise(s,proj(t,w)) for t in long] for s in S[w]],np.int64) for w in S}

def proper_maps(g):
    tri=min(tuple(sorted((u,v,w))) for u,v in g.edges() for w in g[u] if w in g[v])
    c=dict(zip(tri,range(3)))
    done=set(c); order=[]
    while len(done)<len(g):
        v=max(set(g)-done,key=lambda u:(len(set(g[u])&done),g.degree(u),-u))
        order.append((v,set(g[v])&done));done.add(v)
    def dfs(i):
        if i==len(order):
            yield dict(c)
        else:
            v,nb=order[i]
            for a in set(range(4))-{c[u] for u in nb}:
                c[v]=a
                yield from dfs(i+1)
    return dfs(0)

mins={}
perms=list(itertools.permutations(range(4)))
for name,g,rim in [("I",graph("I"),list(range(5))),("L",L,rimL)]:
    rows=[]
    for c in proper_maps(g):
        for p in perms:
            col={v:p[c[v]] for v in g}
            m={v:int(cap[sum(1<<q for q in {col[u] for u in g[v]})]) for v in g}
            bad={v for v in g if m[v].bit_count()<min(3,g.degree(v))}
            rows.append((col,m,bad))
    for i,h in enumerate(rim):
        for step in (1,-1):
            for a,b in itertools.product((1,2),repeat=2):
                left=tuple(rim[(i-step*j)%len(rim)] for j in range(1,a+1))
                right=tuple(rim[(i+step*j)%len(rim)] for j in range(1,b+1))
                seam={h,*left,*right}
                D=np.zeros((len(S[a]),len(S[b])),np.int64)
                for col,m,bad in rows:
                    if col[h]!=0 or bad-seam:continue
                    def ix(w,path):
                        return idS[w][tuple(col[v] for v in path),tuple(m[v] for v in path)]
                    D[ix(a,left),ix(b,right)]+=1
                T=K[a]@D@P[b]
                key=(name,a,b)
                mins[key]=np.minimum(mins[key],T) if key in mins else T

# Turn 5 guarantees every distinct nonzero middle-color transition for
# any H/fan marking at width (1,1), with the projected short promises.
common=np.minimum.reduce(list(mins.values()))
for i,s in enumerate(long):
    for j,t in enumerate(long):
        if s[0][0]==t[0][0]:common[i,j]=0
print("mixed-width common directed transitions:",np.count_nonzero(common),flush=True)
def score(tri):
    cost=sum(a.bit_count()+b.bit_count() for _,(a,b) in (long[i] for i in tri))
    return (cost,tri)
groups=[[i for i,s in enumerate(long) if s[0][0]==x] for x in (1,2,3)]
tri=min((t for t in itertools.product(*groups)
         if all(common[i,j] for i,j in itertools.permutations(t,2))),key=score,default=None)
if tri:
    print("universal bidirected triangle (colors, promised masks):",[long[i] for i in tri])
    for key,M in mins.items():
        print(key,"six transition minima in order 12,13,21,23,31,32:",
              [int(M[i,j]) for i,j in itertools.permutations(tri,2)])
else:
    nbr=[np.flatnonzero(row).tolist() for row in common]
    def walk(start,k):
        @lru_cache(None)
        def dfs(i,m,left):
            if not left:return (i,) if i==start and m.bit_count()==3 else None
            for j in nbr[i]:
                tail=dfs(j,m|1<<long[j][0][0],left-1)
                if tail:return (i,)+tail
        return dfs(start,1<<long[start][0][0],k)
    for i in groups[0]:
        ws=[walk(i,k) for k in (3,4,5)]
        if all(ws):
            print("common based walks, lengths 3/4/5:",[[long[j] for j in w] for w in ws])
            break
    else: print("no common based walks of all three lengths")
print(flush=True)

# Full nonproper multiplicities, not just the sufficient subprofile, on
# two concrete rings with width changes. A shortened tip is now PRIVATE.
F={w:states(w,False) for w in (1,2)}
KF={w:np.array([[match(s,t) for t in F[w]] for s in F[w]],np.int64) for w in F}
lut={}
for w in F:
    table=np.full((4,)*w+(16,)*w,-1,np.int32)
    for i,(cs,masks) in enumerate(F[w]):table[cs+masks]=i
    lut[w]=table
terms=[(15,1),(3,-3),(6,-3),(1,2),(2,6)]
@lru_cache(None)
def exact_sector(name,mark,a,b,flip):
    g=graph(name,mark);n=len(g)
    rim=list(range(5)) if name=="I" else [0,3,2,1]
    step=1 if not flip else -1
    ls=tuple(rim[-step*j%len(rim)] for j in range(1,a+1))
    rs=tuple(rim[step*j%len(rim)] for j in range(1,b+1))
    da,db=len(F[a]),len(F[b])
    D=np.zeros(16*da*db,np.int64)
    for start in range(0,4**(n-1),1<<16):
        z=np.arange(start,min(start+(1<<16),4**(n-1)),dtype=np.int64)
        c=[np.zeros(len(z),np.uint8)]+[((z>>(2*j))&3).astype(np.uint8) for j in range(n-1)]
        bits=[np.uint8(1)<<col for col in c]
        seen=[np.bitwise_or.reduce([bits[t] for t in g[v]],axis=0) for v in range(n)]
        valid=np.ones(len(z),bool)
        for v in set(g)-{0,*ls,*rs}:
            valid &= pc[seen[v]]>=min(3,g.degree(v))
        def ids(w,path):
            return lut[w][tuple(c[v] for v in path)+tuple(cap[seen[v]] for v in path)]
        l,r=ids(a,ls),ids(b,rs)
        assert l.min()>=0 and r.min()>=0
        key=(cap[seen[0]].astype(np.int32)*da+l)*db+r
        D+=np.bincount(key[valid],minlength=len(D))
    D=D.reshape(16,da,db)
    return [(KF[a]@D[[m for m in range(16) if not m&~allow]].sum(axis=0)).astype(object)
            for allow,_ in terms]
def count(word):
    assert all(s[3]==word[(i+1)%len(word)][2] for i,s in enumerate(word))
    tabs=[exact_sector(*s) for s in word]
    total=0
    for j,(_,coef) in enumerate(terms):
        p=tabs[0][j]
        for tab in tabs[1:]: p=p@tab[j]
        total+=coef*int(np.trace(p))
    order=1+sum(len(graph(s[0],s[1]))-1-s[3] for s in word)
    assert 0<=total<=4**(order-1)
    return order,4*total

assert count([("HP",1,1,1,0),("LR",0,1,1,1),("W",0,1,1,1)])[1]==7272
A=("HP",0,1,1,0); B=("I",0,1,2,0); C=("I",0,2,2,0)
D=("I",0,2,1,1); E=("LR",1,1,1,0); G=("W",1,1,1,1)
for word in ([A,B,C,D,E],[A,G,B,C,C,D,E]):
    print("mixed-width word, (order, exact labeled count):",word,count(word),flush=True)
```
