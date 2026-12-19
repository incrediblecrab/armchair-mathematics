```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
import random

start=monotonic()
V=range(40)
P=list(combinations(V,2))
E=[[0]*40 for _ in V]
for i,(x,y) in enumerate(P,1): E[x][y]=E[y][x]=i
alt=(0,9,1,8,2,7,3,6,4,5)
patterns=(alt,tuple(9-i for i in alt))

def check(model):
    blue=set(model)&set(range(1,781))
    f=g={(x,y):int(E[x][y] not in blue) for x,y in P}
    for size in range(3,11):
        f,g=({(x,y):int(E[x][y] not in blue)*sum(g[z,y] for z in range(x+1,y)) for x,y in P},
             {(x,y):int(E[x][y] not in blue)*sum(f[x,z] for z in range(x+1,y)) for x,y in P})
    c=sum(all(E[T[i-1]][T[i]] in blue for i in range(5)) for T in combinations(V,5))
    cert=sum(f.values()),sum(g.values()),c
    print("MODEL",cert,"blue mask bit k for kth lex pair, zero-based:",hex(sum(1<<(i-1) for i in blue)),flush=True)
    assert cert==(0,0,0)

def build(u,v,A,B,s):
    t=Solver(name='cadical195')
    add=t.add_clause
    p=IDPool(start_from=781)
    new=p.id
    def at(L,k):
        if k<len(L):
            for cl in CardEnc.atmost(L,bound=k,vpool=p,encoding=EncType.seqcounter).clauses: add(cl)
    def atleast(L,k): at([-i for i in L],len(L)-k)
    # D is a directed cyclic gap containing a blue 2-edge path.
    D={(x,y):new() for x in V for y in V if (y-x)%40>=2}
    for (x,y),z in D.items():
        for i in range(1,(y-x)%40):
            w=(x+i)%40
            add([-E[x][w],-E[w][y],z])
    for x,y,z in combinations(V,3):
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)):
            if (i,j) in D and (j,k) in D:
                add([-D[i,j],-D[j,k],-E[k][i]])
    F=G={}
    for h in range(2,11):
        H={};J={}
        for x,y in P:
            if y-x+1<h: continue
            a=[E[x][y]]; b=a.copy()
            if h>2:
                a.append(-G[x+1,y]); b.append(-F[x,y-1])
            if h<10:
                H[x,y]=new();J[x,y]=new()
                a.append(H[x,y]); b.append(J[x,y])
            add(a);add(b)
        for x,y in H:
            if (x,y-1) in H:
                add([-H[x,y-1],H[x,y]]);add([-J[x+1,y],J[x,y]])
        F,G=H,J
    add([E[u][v]])
    q={x:new() for x in A+B}
    for x,g in q.items():
        a,b=E[u][x],E[v][x]
        add([-g,a]);add([-g,b]);add([g,-a,-b])
    L=[q[x] for x in A]; at(L,s);atleast(L,s)
    L=[q[y] for y in B]; at(L,15-s);atleast(L,12-s)
    for side in (A,B):
        for x,y in combinations(side,2):add([-q[x],-q[y],-E[x][y]])
    for root,other in ((u,v),(v,u)):
        W=[(root+i)%40 for i in range(1,40)]
        roles={x:[new() for _ in range(3)] for x in W}
        atleast([E[root][x] for x in W],25)
        add([roles[other][1]])
        for side,r in ((A,0 if root==u else 2),(B,2 if root==u else 0)):
            for x in side:add([-q[x],roles[x][r]])
        for x,L in roles.items():
            add([-E[root][x],*L])
            for z in L:add([-z,E[root][x]])
            for z,j in combinations(L,2):add([-z,-j])
        for r in range(3):
            L=[roles[x][r] for x in W]
            at(L,9);atleast(L,7)
        old={}
        for j,x in enumerate(W):
            cur={(r,h):new() for r in range(3) for h in range(1,min(9,j+1)+1)}
            for (r,h),z in cur.items():
                if (r,h) in old:add([-old[r,h],z])
                if r<2:add([-cur[r+1,h],z])
                if h==1:add([-roles[x][r],z])
                elif (r,h-1) in old:add([-roles[x][r],-old[r,h-1],z])
            for r in range(3):
                if (r,9) in old:add([-roles[x][r],-old[r,9]])
            old=cur
        for x,y in combinations(W,2):
            for r in range(3):
                for k in range(r+1):add([-roles[x][r],-roles[y][k],-E[x][y]])
    # Endpoint flags factor the K4-gap tests over all actual matching choices.
    good={}
    for side,l,r in ((A,u,v),(B,v,u)):
        for w in side:
            h=good[w]=new()
            for pair in ((l,w),(w,r)):
                if pair in D:add([-h,-D[pair]])
    M={(x,y):new() for x in A for y in B}
    for x in A:at([M[x,y] for y in B],1)
    spare=[]
    for y in B:
        L=[M[x,y] for x in A];at(L,1)
        if s<9:
            z=new();spare.append(z);L=L+[z]
        add([-q[y],*L])
        if s==9:add([-q[y],good[y]])
    at(spare,9-s)
    for (x,y),m in M.items():
        edge=E[x][y]
        for z in (q[x],q[y],edge,good[x],good[y]):add([-m,z])
        for z in (good[x],good[y]):add([-q[x],-q[y],-edge,z])
    # Each vertex has <=27 blue neighbors by the 3 red-clique levels.
    for x in V:at([E[x][y] for y in V if y!=x],27)
    # Red tests with all s short-clique vertices and 10-s outsiders.
    for S in combinations(A,s):
        SS=set(S);guard=[q[x] for x in A if x not in SS]
        for T0 in combinations([x for x in V if x not in SS],10-s):
            T=sorted(S+T0)
            for path in patterns:
                cl=[E[T[i]][T[j]] for i,j in zip(path,path[1:]) if T[i] not in SS or T[j] not in SS]
                add(guard+cl)
    return t,q

anc=[]
for d in (12,28):
    for lo in range(1,(39-d)//2+1):
        u,v=(lo,lo+d) if d==12 else (lo+d,lo)
        A=[(u+i)%40 for i in range(1,12)]
        B=[(v+i)%40 for i in range(1,28)]
        anc.append((u,v,A,B))
# Keep the lists self-contained: bit i = UNSAT for ith lexicographic hole pair
# in *arc-index* order. A set bit certifies all four values of c at once.
random.Random(405).shuffle(anc)
total=Counter()
for u,v,A,B in anc:
    if monotonic()-start>258:break
    t,q=build(u,v,A,B,9)
    HH=list(combinations(A,2))
    t.conf_budget(1800)
    r=t.solve_limited()
    if r is True:check(t.get_model());break
    bits=0;unknown=0;tested=0
    for i,h in enumerate(HH):
        if monotonic()-start>263:break
        if r is False:status=False
        else:
            t.conf_budget(1200)
            status=t.solve_limited(assumptions=[-q[x] if x in h else q[x] for x in A])
        tested+=1
        if status is False:bits|=1<<i
        elif status is True:check(t.get_model());raise SystemExit
        else:unknown+=1
    total.update(U=bits.bit_count(),unknown=unknown,tested=tested)
    print("u v tested U unknown UNSATbits",u,v,tested,bits.bit_count(),unknown,hex(bits),
          "elapsed",round(monotonic()-start,1),flush=True)
    t.delete()
print("joint-c full-order",dict(total),"local-only rejections 0; unknown is not UNSAT",flush=True)
```
