```python
from itertools import combinations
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
alt=(0,9,1,8,2,7,3,6,4,5)
paths=(alt,tuple(9-i for i in alt))
def verify(model):
    blue=set(model)&set(range(1,781))
    F=G={(x,y):int(E[x][y] not in blue) for x,y in P}
    for _ in range(3,11):
        F,G=({(x,y):int(E[x][y] not in blue)*sum(G[z,y] for z in range(x+1,y)) for x,y in P},
             {(x,y):int(E[x][y] not in blue)*sum(F[x,z] for z in range(x+1,y)) for x,y in P})
    c=sum(all(E[q[i-1]][q[i]] in blue for i in range(5)) for q in combinations(V,5))
    cert=sum(F.values()),sum(G.values()),c
    print("MODEL I,R,C",cert,"blue mask, least significant bit first, lex pairs",hex(sum(1<<(i-1) for i in blue)),flush=True)
    assert cert==(0,0,0)
    raise SystemExit

def words(a,b,w):
    if b==9:yield w
    if a<9:yield from words(a+1,b,w+(1,))
    if b<a:yield from words(a,b+1,w+(0,))
W=list(words(0,0,()))
assert len(W)==4862
aw=(1<<len(W))-1
sb=[sum(1<<j for j,w in enumerate(W) if w[i]) for i in range(18)]
def redfail(R):
    n=len(R);F=G=None
    for h in range(2,11):
        H=[[0]*n for _ in R];J=[[0]*n for _ in R]
        for d in range(h-1,n):
            for i in range(n-d):
                j=i+d
                a=b=R[i][j]
                if h>2:a&=G[i+1][j];b&=F[i][j-1]
                H[i][j]=a|H[i][j-1];J[i][j]=b|J[i+1][j]
        F,G=H,J
    fail=0
    for i in range(n):fail|=F[i][-1]|G[0][i]
    return fail
def project(core):
    seq=sorted(range(20),key=core.__getitem__)
    R=[[0]*20 for _ in seq]
    for i,j in combinations(range(20),2):
        x,y=sorted((seq[i],seq[j]))
        if x and y!=19:R[i][j]=aw^(sb[x-1]&~sb[y-1])
    return aw^redfail(R)
def bits(b):
    while b:
        a=b&-b
        yield a.bit_length()-1
        b-=a

# Full-order unit propagation for the actual copy clauses. In each bit world
# one additional edge is red; compare this with the all-unchanged world 780.
# The blue analogue is a four-edge clockwise path on a proper arc.
univ=(1<<781)-1
def closure(B,R):
    B=set(B);R=set(R)
    while True:
        if B&R:return None
        adj=[0]*80
        for z in B:
            x,y=P[z-1]
            for a,b in ((x,y),(y,x)):
                j=b if b>a else b+40
                adj[a]|=1<<j
                if j+40<80:adj[a+40]|=1<<(j+40)
        rr=set()
        for x in V:
            reach=1<<x
            limit=(1<<(x+40))-1
            for _ in range(4):
                nxt=0
                for j in bits(reach):nxt|=adj[j]
                reach=nxt&limit
            for j in bits(reach):rr.add(E[x][j%40])
        if rr&B:return None
        R|=rr
        mat=[[0]*40 for _ in V]
        for z,(x,y) in enumerate(P,1):
            mat[x][y]=univ if z in R else 0 if z in B else 1<<(z-1)
        fail=redfail(mat)
        if fail>>780:return None
        add={j+1 for j in bits(fail)}-B
        if not add:return B,R
        B|=add

class Instance:
    def __init__(self,u,v,A,B,one):
        self.t=t=Solver(name="cadical195")
        self.p=p=IDPool(start_from=781)
        new=p.id;add=t.add_clause
        def at(L,k):
            if k<len(L):
                for cl in CardEnc.atmost(L,bound=k,vpool=p,encoding=EncType.seqcounter).clauses:add(cl)
        def atleast(L,k):at([-z for z in L],len(L)-k)
        self.at=at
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
        add([E[u][v]])
        for x in V:at([E[x][y] for y in V if y!=x],27)
        if one:
            S,T,H=({x:new() for x in A} for _ in range(3))
            self.S,self.T,self.H=S,T,H
            Ou,Ov={},{}
            for x in A+B:
                a,b=E[u][x],E[v][x]
                g=Ou[x]=new();j=Ov[x]=new()
                for z,i,k in ((g,a,-b),(j,-a,b)):
                    add([-z,i]);add([-z,k]);add([z,-i,-k])
                if x in S:
                    L=[S[x],T[x],H[x]];add(L);at(L,1)
                    for z in L[:2]:add([-z,a]);add([-z,b])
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
                    if (x,y) in D:add([-S[x],-T[y],-E[x][y],-D[x,y]])
            add([-D[v,u]])
            for i,x in enumerate(A):
                L=[M[x,y] for y in A[i+1:]];at(L,1);add([-S[x],*L])
                L=[M[y,x] for y in A[:i]];at(L,1);add([-T[x],*L])
        else:
            q=self.q={y:new() for y in B}
            for x in A:add([E[u][x]]);add([E[v][x]])
            for x,y in combinations(A,2):add([-E[x][y]])
            for y,g in q.items():
                a,b=E[u][y],E[v][y]
                add([-g,a]);add([-g,b]);add([g,-a,-b])
            for x,y in combinations(B,2):add([-q[x],-q[y],-E[x][y]])
            at(list(q.values()),7);atleast(list(q.values()),4)
            for root,other in ((u,v),(v,u)):
                seq=[(root+i)%40 for i in range(1,40)]
                roles={x:[new() for _ in range(3)] for x in seq}
                for x,L in roles.items():
                    add([-E[root][x],*L]);at(L,1)
                    for z in L:add([-z,E[root][x]])
                add([roles[other][1]])
                for x in A:add([roles[x][0 if root==u else 2]])
                for y in B:add([-q[y],roles[y][2 if root==u else 0]])
                atleast([E[root][x] for x in seq],25)
                for r in range(3):
                    L=[roles[x][r] for x in seq];at(L,9);atleast(L,7)
                old={}
                for x in seq:
                    cur={(r,h):new() for r in range(3) for h in range(1,10)}
                    for (r,h),z in cur.items():
                        if old:add([-old[r,h],z])
                        if r<2:add([-cur[r+1,h],z])
                        if h==1:add([-roles[x][r],z])
                        elif old:add([-roles[x][r],-old[r,h-1],z])
                    if old:
                        for r in range(3):add([-roles[x][r],-old[r,9]])
                    old=cur
                for x,y in combinations(seq,2):
                    for r in range(3):
                        for k in range(r+1):add([-roles[x][r],-roles[y][k],-E[x][y]])
            spare=[];M={}
            for y in B:
                j=new();spare.append(j)
                L=[]
                for x in A:
                    m=M[x,y]=new();L.append(m)
                    add([-m,q[y]]);add([-m,E[x][y]])
                    for h,k in ((u,x),(x,v),(v,y),(y,u)):
                        if (h,k) in D:add([-q[y],-E[x][y],-D[h,k]])
                add([-q[y],j,*L]);at(L,1)
            at(spare,1)
            for x in A:at([M[x,y] for y in B],1)
            self.cliquecuts(A,[],set(),set(),(8,7))
    def cliquecuts(self,L,guard,blue,red,sizes):
        SS=set(L);out=sorted(set(V)-SS);clauses=set()
        for k in sizes:
            for a in combinations(sorted(L),k):
                for b in combinations(out,10-k):
                    T=sorted(a+b)
                    for pat in paths:
                        c=[]
                        for i,j in zip(pat,pat[1:]):
                            x,y=T[i],T[j]
                            if x in SS and y in SS:continue
                            e=E[x][y]
                            if e in blue:break
                            if e not in red:c.append(e)
                        else:clauses.add(tuple(sorted(c)))
        for c in sorted(clauses,key=len):self.t.add_clause(guard+list(c))
    def run(self,asm,n):
        self.t.conf_budget(n)
        r=self.t.solve_limited(assumptions=list(dict.fromkeys(asm)))
        if r is True:verify(self.t.get_model())
        return r

# Exactly the eleven hole placements left by the word-by-word full solves.
remaining=[(7,27,[0]),(5,25,[0]),(3,23,[1]),(4,24,[1]),(8,28,[0]),
           (21,1,[0]),(23,3,[16]),(22,2,[0,17]),(9,29,[0,1])]
done=0
for u,v,holes in remaining:
    if monotonic()-start>181:break
    A=[(u+i)%40 for i in range(1,20)]
    B=[(v+i)%40 for i in range(1,20)]
    f=Instance(u,v,A,B,True)
    for k in holes:
        if monotonic()-start>182:break
        x=A[k];C=[z for z in A if z!=x];core=[u,*C,v]
        ok=project(core)
        stat=Counter();un=[]
        for j in bits(ok):
            if monotonic()-start>184:break
            w=W[j];asm=[f.H[x]]+[f.S[z] if a else f.T[z] for z,a in zip(C,w)]
            blue={E[u][v]}|{E[r][z] for r in (u,v) for z in C}
            red={E[z][h] for i,z in enumerate(C) for l,h in enumerate(C[i+1:],i+1) if not(w[i] and not w[l])}
            for b in (0,1):
                L=sorted(z for z,d in zip(C,w) if d==b)
                blue.update(E[L[0]][z] for z in range(L[-1]+1,40))
                blue.update(E[L[-1]][z] for z in range(L[0]))
            prop=closure(blue,red)
            if prop is None:stat['40_UP']+=1;continue
            blue,red=prop;asm+=list(blue)+[-z for z in red]
            if f.run(asm,900) is False:stat['40_SAT_U']+=1;continue
            gate=f.p.id()
            for b in (0,1):
                L=[z for z,d in zip(C,w) if d==b]
                f.cliquecuts(L,[-gate],blue,red,(9,8))
            r=f.run(asm+[gate],24000)
            f.t.add_clause([-gate])
            if r is False:stat['40_SAT_U']+=1
            else:un.append(j)
        n=stat['40_UP']+stat['40_SAT_U']
        done+=int(n==ok.bit_count())
        print("c18",u,v,"hole index",k,"core-projected",ok.bit_count(),"full-order",dict(stat),
              "unknown word IDs",un,"unattempted",ok.bit_count()-n-len(un),"elapsed",round(monotonic()-start,1),flush=True)
    f.t.delete()
print("additional completed c18 hole placements",done,"of 11",flush=True)

# The 30 historical 8-of-8 branch IDs were not supplied. Retest their entire
# 76-branch superset. Test the most constrained common counts first.
tot=Counter()
anc=[]
for lo in (1,2,3,4,5,8,15,12,6,7,9,10,11,13,14):
    for d in (31,9):
        if 2*lo+d>39:continue
        anc.append((lo+d,lo) if d==31 else (lo,lo+d))
for u,v in anc:
    if monotonic()-start>254:break
    A=[(u+i)%40 for i in range(1,9)];B=[(v+i)%40 for i in range(1,31)]
    f=Instance(u,v,A,B,False)
    parent=f.run([],2200)
    results={}
    for b in (7,6,5,4):
        if monotonic()-start>266:break
        if parent is False:r=False
        else:
            gate=f.p.id()
            for cl in CardEnc.equals(list(f.q.values()),bound=b,vpool=f.p,encoding=EncType.seqcounter).clauses:
                f.t.add_clause([-gate,*cl])
            r=f.run([gate],17000)
            f.t.add_clause([-gate])
        results[8+b]='U' if r is False else '?'
    print("8-of-8",u,v,"full K40 by c",results,"elapsed",round(monotonic()-start,1),flush=True)
    tot.update(results.values());f.t.delete()
print("8-of-8 full-order",dict(tot),"local-only placement rejections 0",flush=True)
```
