```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start=monotonic()
V=range(40)
P=list(combinations(V,2))
E=[[0]*40 for _ in V]
for i,(x,y) in enumerate(P,1): E[x][y]=E[y][x]=i
def words(a,b,w):
    if b==9: yield w
    if a<9: yield from words(a+1,b,w+(1,))
    if b<a: yield from words(a,b+1,w+(0,))
W=list(words(0,0,()))
assert len(W)==4862
ALL=(1<<len(W))-1
sb=[sum(1<<j for j,w in enumerate(W) if w[i]) for i in range(18)]
def subwords(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z-=a

# Maximal blue graph for the word on the core and six neighbors exclusive
# to one anchor. A projected failure is sound even if extra blue edges in
# the maximal graph would make a blue C5.
@lru_cache(maxsize=3000)
def projection(seq):
    # Core labels 0=u,19=v; outsider codes (20+slot) or (50+slot).
    # Slot is the number of core vertices before it, starting at u.
    n=len(seq)
    def red(x,y):
        if x>y:x,y=y,x
        if y<20:
            if x==0 or y==19:return 0
            return ALL^(sb[x-1]&~sb[y-1])
        if x>=20:return ALL
        root=0 if y<50 else 19
        slot=y-(20 if root==0 else 50)
        if x in (0,19):return 0 if root==x else ALL
        if slot==20:return 0
        return ALL if (x>=slot if root==0 else x<slot) else 0
    R=[[red(x,y) for y in seq] for x in seq]
    F=G=None
    for h in range(2,11):
        H=[[0]*n for _ in seq];J=[[0]*n for _ in seq]
        for d in range(h-1,n):
            for i in range(n-d):
                j=i+d
                a=b=R[i][j]
                if h>2:a&=G[i+1][j];b&=F[i][j-1]
                H[i][j]=a|H[i][j-1];J[i][j]=b|J[i+1][j]
        F,G=H,J
    fail=0
    for i in range(n):fail|=F[i][-1]|G[0][i]
    return ALL^fail

def layouts(u,v,x):
    core=[u]+[(u+i)%40 for i in range(1,20) if (u+i)%40!=x]+[v]
    code={w:i for i,w in enumerate(core)}
    gaps={}
    for y in V:
        if y not in code:
            a=sum(z<y for z in core)
            gaps.setdefault(a,[]).append(y)
    groups=list(gaps.values())
    caps=tuple(map(len,groups))
    opts=[p for p in product(*(range(min(k,6)+1) for k in caps)) if sum(p)==6]
    feasible=[]
    for base in (20,50):
        choices=[]
        for p in opts:
            d=code.copy()
            for group,k in zip(groups,p):
                for y in group[:k]:
                    slot=sum((z-u)%40<(y-u)%40 for z in core)
                    d[y]=base+slot
            allow=projection(tuple(d[y] for y in sorted(d)))
            if allow:choices.append((p,allow))
        feasible.append(choices)
    ok=0
    for p,b in feasible[0]:
        for q,c in feasible[1]:
            if all(a+j<=k for a,j,k in zip(p,q,caps)):ok|=b&c
    return core,ok

def countmodel(model):
    blue=set(model)&set(range(1,781))
    F=G={(x,y):int(E[x][y] not in blue) for x,y in P}
    for _ in range(3,11):
        F,G=({(x,y):int(E[x][y] not in blue)*sum(G[z,y] for z in range(x+1,y)) for x,y in P},
             {(x,y):int(E[x][y] not in blue)*sum(F[x,z] for z in range(x+1,y)) for x,y in P})
    c=sum(all(E[q[i-1]][q[i]] in blue for i in range(5)) for q in combinations(V,5))
    cert=sum(F.values()),sum(G.values()),c
    print("MODEL I,R,C",cert,"lex-edge mask, bit 0={0,1}",hex(sum(1<<(i-1) for i in blue)),flush=True)
    assert cert==(0,0,0)

def full(u,v,A):
    t=Solver(name="cadical195");p=IDPool(start_from=781)
    new=p.id;add=t.add_clause
    def at(L,k):
        if k<len(L):
            for cl in CardEnc.atmost(L,bound=k,vpool=p,encoding=EncType.seqcounter).clauses:add(cl)
    def atleast(L,k):at([-z for z in L],len(L)-k)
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
    D={(x,y):new() for x in V for y in V if (y-x)%40>=2}
    for (x,y),z in D.items():
        for k in range(1,(y-x)%40):
            w=(x+k)%40;add([-E[x][w],-E[w][y],z])
    for Q in combinations(V,3):
        for j in range(3):
            a,b,c=Q[j],Q[(j+1)%3],Q[(j+2)%3]
            if (a,b) in D and (b,c) in D:add([-D[a,b],-D[b,c],-E[a][c]])
    add([E[u][v]]);add([-D[v,u]])
    S,T,H=({x:new() for x in A} for _ in range(3))
    Ou,Ov={},{}
    for x in V:
        if x in (u,v):continue
        a,b=E[u][x],E[v][x]
        g=Ou[x]=new();j=Ov[x]=new()
        for z,i,k in ((g,a,-b),(j,-a,b)):
            add([-z,i]);add([-z,k]);add([z,-i,-k])
        if x in S:
            add([S[x],T[x],H[x]]);at([S[x],T[x],H[x]],1)
            for z in (S[x],T[x]):add([-z,a]);add([-z,b])
            add([-H[x],-a,-b])
        else:add([-a,-b])
    for root,other,O in ((u,v,Ou),(v,u,Ov)):
        L=list(O.values());atleast(L,6);at(L,8)
        seq=[(root+i)%40 for i in range(1,40)]
        roles={}
        for x in seq:
            if x==other:roles[x]=[(2 if root==u else 0,E[u][v])]
            else:
                roles[x]=[(2 if root==u else 0,O[x])]
                if x in S:roles[x]+=[(0 if root==u else 1,S[x]),(1 if root==u else 2,T[x])]
        for x,y in combinations(seq,2):
            for r,z in roles[x]:
                for k,h in roles[y]:
                    if r>=k:add([-z,-h,-E[x][y]])
    M={}
    for i,x in enumerate(A):
        if (u,x) in D:add([-S[x],-D[u,x]])
        if (x,v) in D:add([-T[x],-D[x,v]])
        for y in A[i+1:]:
            m=M[x,y]=new()
            for z in (S[x],T[y],E[x][y]):add([-m,z])
            if (x,y) in D:add([-m,-D[x,y]])
    for i,x in enumerate(A):
        L=[M[x,y] for y in A[i+1:]];at(L,1);add([-S[x],*L])
        L=[M[y,x] for y in A[:i]];at(L,1);add([-T[x],*L])
    return t,S,T,H,p
# word-by-word full solves, not one unrestricted solve per hole as in turn 5.
tot=Counter()
for lo in (7,9,1,5,3,2,8,4,6):
    for u,v in ((lo+20,lo),(lo,lo+20)):
        if monotonic()-start>258:break
        A=[(u+i)%40 for i in range(1,20)]
        t,S,T,H,p=full(u,v,A)
        local=proven=unknown=0
        counts=Counter()
        for i,x in enumerate(A):
            if monotonic()-start>264:break
            core,ok=layouts(u,v,x)
            counts['projected_words']+=ok.bit_count()
            if not ok:local|=1<<i;continue
            finished=True
            for j in subwords(ok):
                if monotonic()-start>266:finished=False;break
                w=W[j];C=core[1:-1]
                asm=[H[x]]+[S[z] if a else T[z] for z,a in zip(C,w)]
                # Any 9-clique forces blue from its minimum to all vertices
                # beyond its maximum and vice versa, by the two red patterns.
                for bit in (0,1):
                    L=sorted(z for z,a in zip(C,w) if a==bit)
                    asm.extend(E[L[0]][y] for y in range(L[-1]+1,40))
                    asm.extend(E[L[-1]][y] for y in range(L[0]))
                t.conf_budget(1800);r=t.solve_limited(assumptions=list(dict.fromkeys(asm)))
                if r is True:countmodel(t.get_model());raise SystemExit
                if r is None:finished=False;counts['unknown_words']+=1
                else:counts['full_U_words']+=1
            if finished:proven|=1<<i
            else:unknown|=1<<i
        t.delete()
        print("anchors",u,v,"hole masks local / full U after projection / unknown",hex(local),hex(proven),hex(unknown),
              dict(counts),"sec",round(monotonic()-start,1),flush=True)
        tot.update(counts);tot.update(local_holes=local.bit_count(),full_holes=proven.bit_count(),
                                     unknown_holes=unknown.bit_count(),complete=int((local|proven)==(1<<19)-1))
    if monotonic()-start>258:break
print("c18 one-gap result",dict(tot),flush=True)
```
