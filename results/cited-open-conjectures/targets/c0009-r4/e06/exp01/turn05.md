```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# One occupied arc, c=18. Compress the exact three-K4 two-outsider tables:
# a forbidden blue perimeter becomes the corresponding clause on its edges.
# For the full instance enforce all nine actual matching edges, not just three.
start=monotonic()
V=range(40)
P=list(combinations(V,2))
E=[[0]*40 for _ in V]
for i,(x,y) in enumerate(P,1): E[x][y]=E[y][x]=i
alt=(0,9,1,8,2,7,3,6,4,5)
paths=(alt,tuple(9-i for i in alt))

def words(a,b,w):
    if b==9:
        yield w
        return
    if a<9: yield from words(a+1,b,w+(1,))
    if b<a: yield from words(a,b+1,w+(0,))
W=list(words(0,0,()))
assert len(W)==4862
ALL=(1<<len(W))-1
Sbits=[sum(1<<j for j,w in enumerate(W) if w[i]) for i in range(18)]
def projected(cut):
    # Core labels: 0=start anchor, 1..18 common, 19=end anchor.
    # Maximal compatible blue graph on each word, retaining every optional
    # forward source-to-sink edge. It has no blue cyclic C5 on this core.
    T=list(range(cut,20))+list(range(cut))
    red={}
    for i,j in combinations(range(20),2):
        x,y=sorted((T[i],T[j]))
        red[i,j]=0 if x==0 or y==19 else ALL^(Sbits[x-1] & ~Sbits[y-1])
    F=G={}
    for n in range(2,11):
        H={};J={}
        for d in range(n-1,20):
            for i in range(20-d):
                j=i+d
                a=b=red[i,j]
                if n>2: a &= G[i+1,j]; b &= F[i,j-1]
                H[i,j]=a|H.get((i,j-1),0)
                J[i,j]=b|J.get((i+1,j),0)
        F,G=H,J
    fail=0
    for z in (*F.values(),*G.values()): fail|=z
    return ALL^fail
OK=[projected(i) for i in range(20)]
print("exact projected word counts by core cut", [x.bit_count() for x in OK],flush=True)

def cert(model):
    blue=set(model)&set(range(1,781))
    f=g={(x,y):int(E[x][y] not in blue) for x,y in P}
    for _ in range(3,11):
        f,g=({(x,y):int(E[x][y] not in blue)*sum(g[k,y] for k in range(x+1,y)) for x,y in P},
             {(x,y):int(E[x][y] not in blue)*sum(f[x,k] for k in range(x+1,y)) for x,y in P})
    c=sum(all(E[q[i-1]][q[i]] in blue for i in range(5)) for q in combinations(V,5))
    result=sum(f.values()),sum(g.values()),c
    print("MODEL I,R,C",result,"lex-edge blue mask, bit 0={0,1}",hex(sum(1<<(i-1) for i in blue)),flush=True)
    assert result==(0,0,0)

def full(u,v,A):
    t=Solver(name="cadical195")
    p=IDPool(start_from=781)
    add=t.add_clause; new=p.id
    def at(L,k):
        if k<len(L):
            for cl in CardEnc.atmost(L,bound=k,vpool=p,encoding=EncType.seqcounter).clauses:add(cl)
    def atleast(L,k):at([-z for z in L],len(L)-k)
    def exact(L,k):at(L,k);atleast(L,k)
    def imply_and(g,a,b):
        add([-g,a]);add([-g,b]);add([g,-a,-b])
    # Red avoidance, prefix DP valid for the fixed natural cut.
    F=G={}
    for n in range(2,11):
        H,J={},{}
        for x,y in P:
            if y-x<n-1:continue
            a=[E[x][y]];b=a.copy()
            if n>2:a.append(-G[x+1,y]);b.append(-F[x,y-1])
            if n<10:
                H[x,y]=new();J[x,y]=new()
                a.append(H[x,y]);b.append(J[x,y])
            add(a);add(b)
        for x,y in H:
            if (x,y-1) in H:
                add([-H[x,y-1],H[x,y]]);add([-J[x+1,y],J[x,y]])
        F,G=H,J
    # A C5 is two successive clockwise blue two-edge paths plus closing edge.
    D={(x,y):new() for x in V for y in V if (y-x)%40>=2}
    for (x,y),z in D.items():
        for k in range(1,(y-x)%40):
            w=(x+k)%40
            add([-E[x][w],-E[w][y],z])
    for Q in combinations(V,3):
        for j in range(3):
            a,b,c=Q[j],Q[(j+1)%3],Q[(j+2)%3]
            if (a,b) in D and (b,c) in D:add([-D[a,b],-D[b,c],-E[a][c]])
    add([E[u][v]])
    S={x:new() for x in A};T={x:new() for x in A}
    exact(list(S.values()),9);exact(list(T.values()),9)
    only1={};only2={};holes={}
    for x in V:
        if x in (u,v):continue
        a,b=E[u][x],E[v][x]
        only1[x]=new();only2[x]=new()
        imply_and(only1[x],a,-b);imply_and(only2[x],b,-a)
        if x in S:
            h=holes[x]=new()
            exact([S[x],T[x],h],1)
            for z in (S[x],T[x]):
                add([-z,a]);add([-z,b])
            add([-h,-a,-b])
        else:add([-a,-b])
    for O in (only1,only2):
        L=list(O.values());at(L,8);atleast(L,6)
        for x,y in combinations(O,2):add([-O[x],-O[y],-E[x][y]])
    # S,T both have size nine. The remaining level in each respective blue
    # neighborhood is forced. Each blue neighbor pair must increase in level.
    for root,other in ((u,v),(v,u)):
        O=only1 if root==u else only2
        order=[(root+k)%40 for k in range(1,40)]
        roles={}
        for x in order:
            if x==other:
                roles[x]=[(2 if root==u else 0,E[u][v])]
            else:
                roles[x]=[(2 if root==u else 0,O[x])]
                if x in S:
                    roles[x]+=[(0 if root==u else 1,S[x]),(1 if root==u else 2,T[x])]
        for x,y in combinations(order,2):
            for r,z in roles[x]:
                for k,h in roles[y]:
                    if r>=k:add([-z,-h,-E[x][y]])
    M={}
    for i,x in enumerate(A):
        for y in A[i+1:]:
            m=M[x,y]=new()
            for z in (S[x],T[y],E[x][y]):add([-m,z])
            # All four perimeter edges in this matched K4 are unsubdividable.
            if (x,y) in D:add([-m,-D[x,y]])
        if (u,x) in D:add([-S[x],-D[u,x]])
        if (x,v) in D:add([-T[x],-D[x,v]])
    if (v,u) in D:add([-D[v,u]])
    for i,x in enumerate(A):
        L=[M[x,y] for y in A[i+1:]]
        at(L,1);add([-S[x],*L])
        L=[M[y,x] for y in A[:i]]
        at(L,1);add([-T[x],*L])
    for x in V:at([E[x][y] for y in V if x!=y],27)
    # Any 9-clique plus one exterior vertex forces a blue edge to its
    # opposite extreme. Compile the two single-clique fans symbolically.
    for role in (S,T):
        seq=sorted(A)
        for i,x in enumerate(seq):
            a,b=new(),new()
            add([a,-role[x]]+[role[y] for y in seq[:i]])
            add([b,-role[x]]+[role[y] for y in seq[i+1:]])
            for y in V:
                if y==x:continue
                if y>max(A) or y<min(A):
                    add([-a,E[x][y]] if y>max(A) else [-b,E[x][y]])
            # Works also at a wraparound cut: y is beyond the *actual* max/min.
            for y in V:
                if y>x:
                    add([-a,E[x][y]]+[role[z] for z in seq if z>=y])
                if y<x:
                    add([-b,E[x][y]]+[role[z] for z in seq if z<=y])
    return t,holes,S,T

# For a length-19 arc there is one gap. Reflect the original linear order,
# not the cyclic red test. State exactly which hole positions are discharged.
branches=[]
for lo in (9,1,5,3,7,2,8,4,6):
    for u,v in ((lo+20,lo),(lo,lo+20)):
        branches.append((u,v))
tot=Counter()
for u,v in branches:
    if monotonic()-start>252:break
    A=[(u+k)%40 for k in range(1,20)]
    t,hole,S,T=full(u,v,A)
    parent=None
    t.conf_budget(3000);parent=t.solve_limited()
    if parent is True:cert(t.get_model());break
    U=local=unk=0
    for k,x in enumerate(A):
        if monotonic()-start>260:break
        core=[u]+[y for y in A if y!=x]+[v]
        cut=core.index(min(core))
        valid=OK[cut]
        if not valid:
            local|=1<<k;continue
        if parent is False:r=False
        else:
            t.conf_budget(2200)
            r=t.solve_limited(assumptions=[hole[x]])
        if r is False:U|=1<<k
        elif r is True:cert(t.get_model());raise SystemExit
        else:unk|=1<<k
    print("anchors",u,v,"parent",parent,"19 hole bits in clockwise arc order: local/fullU/unknown",
          hex(local),hex(U),hex(unk),"seconds",round(monotonic()-start,1),flush=True)
    tot.update(local=local.bit_count(),fullU=U.bit_count(),unknown=unk.bit_count(),
               exhausted_parents=int((local|U)==(1<<19)-1))
    t.delete()
print("one-gap c=18",dict(tot),flush=True)
```
