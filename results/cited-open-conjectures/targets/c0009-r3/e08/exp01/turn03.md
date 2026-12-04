```python
import base64, zlib, time
src = r'''
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer
import math, time

def bad(e):
    n=len(e); L=R=e
    for k in range(3,9):
        A=[[0]*n for _ in e]; B=[[0]*n for _ in e]
        for j in range(k-1,n):
            x=0
            for i in range(j-k+1,-1,-1):
                x|=R[i+1][j]; A[i][j]=e[i][j]&x
        for i in range(n-k+1):
            x=0
            for j in range(i+k-1,n):
                x|=L[i][j-1]; B[i][j]=e[i][j]&x
        L,R=A,B
    x=0
    for i,j in combinations(range(n),2): x|=L[i][j]|R[i][j]
    return x

def mirror(w,c):
    return w[::-1].translate(str.maketrans('UW','WU')),(1-c)%(len(w)+1)

def branches():
    rows=[]
    for u,wc in [(7,7),(7,6),(6,7)]:
        d=u+wc; m=d+1; words=[]
        for p in combinations(range(d),u):
            w=''.join('U' if i in p else 'W' for i in range(d))
            if all(w[:i].count('W')+w[i:].count('U')<=7 for i in range(m)):
                words.append(w)
        assert len(words)==429
        full=(1<<len(words))-1
        U=[0]+[sum(1<<j for j,w in enumerate(words) if w[i]=='U') for i in range(d)]
        r=[[0]*m for _ in range(m)]
        for i,j in combinations(range(1,m),2): r[i][j]=r[j][i]=full^(U[i]&~U[j])
        for c in range(m):
            o=[(i+c)%m for i in range(m)]
            e=[[r[i][j] for j in o] for i in o]
            live=full^bad(e); options=[[] for _ in words]
            for g in range(m+1):
                pre=(c+g-1)%m
                for side in (0,1): # 0: only prefix can be blue; 1: only suffix
                    a=[full if i==0 or ((i<=pre)==bool(side)) else 0 for i in o]
                    h=[row[:g]+[a[i]]+row[g:] for i,row in enumerate(e)]
                    h.insert(g,a[:g]+[0]+a[g:])
                    x=live&~bad(h)
                    while x:
                        b=x&-x; options[b.bit_length()-1].append((g,side)); x-=b
            for i,w in enumerate(words):
                if (live>>i)&1 and (w,c)<=mirror(w,c):
                    rows.append((w,c,options[i]))
    assert sum(1 if (w,c)==mirror(w,c) else 2 for w,c,_ in rows)==545
    return rows

class Search:
    def __init__(self,d,n=24,name='cadical195'):
        self.d=d; self.n=n; m=self.m=d+1
        self.nv=1; self.cs=C=[[1]]
        def new():
            self.nv+=1
            return self.nv
        self.new=new
        def add(*ls):
            if 1 not in ls: C.append([l for l in ls if l!=-1])
        def both(a,b):
            if a==1 or b==-1 or a==b: return b
            if b==1 or a==-1: return a
            z=new(); add(-z,a); add(-z,b); add(z,-a,-b)
            return z
        E=self.E=[[0]*n for _ in range(n)]
        T=self.T=[[-1]*n for _ in range(n)]
        I=[[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            E[i][j]=E[j][i]=new()
            T[i][j]=new() if i<m<=j else 1; T[j][i]=-T[i][j]
            I[i][j]=I[j][i]=new()
        for i in range(m):
            for x in range(m,n):
                if i: add(-T[i][x],T[i-1][x])
                if x+1<n: add(-T[i][x],T[i][x+1])
        self.G={(x,g):both(T[g-1][x] if g else 1,T[x][g] if g<m else 1)
                for x in range(m,n) for g in range(m+1)}
        H={(k,i,j):new() for k in range(3,8) for i in range(n) for j in range(n) if i!=j}
        for a,b,c in combinations(range(n),3):
            i,j,x=(b,c,a) if a<m<=b else (a,b,c)
            for p,t,q,f in ((x,i,j,T[x][i]),(i,x,j,both(T[i][x],T[x][j])),(i,j,x,T[j][x])):
                if f==-1: continue
                for s,y,u,v in ((p,t,q,1),(p,q,t,-1),(t,p,q,-1)):
                    add(-f,-E[s][y],-E[y][u],v*I[s][u])
                for s,u in ((p,q),(q,p)):
                    for k in range(3,9):
                        prev=-E[u][t] if k==3 else H[k-1,u,t]
                        end=-1 if k==8 else H[k,s,u]
                        add(-f,E[s][u],-prev,end)
        def cap(ls,k):
            f=CardEnc.atmost(ls,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=max(self.nv,f.nv); C.extend(f.clauses)
        for i in range(n):
            if d<n-1: cap([E[i][j] for j in range(n) if i!=j],d)
        if n==24:
            D=n*d-306; base=n-1-d; exc=[]
            for i in range(n):
                with ITotalizer(lits=[-E[i][j] for j in range(n) if j!=i],
                                ubound=min(n-2,base+D),top_id=self.nv) as t:
                    self.nv=t.top_id; C.extend(t.cnf.clauses)
                    exc.extend(t.rhs[base:base+D])
                    if len(t.rhs)>base+D: add(-t.rhs[base+D])
            cap(exc,D)
        self.s=Solver(name=name,bootstrap_with=C)
        self.cache={}

    def assumptions(self,row):
        w,c,opt=row; m=self.m; n=self.n; E=self.E
        if (w,c) in self.cache: return self.cache[w,c]
        a=lambda i:(i-c)%m
        fixed=[E[a(0)][a(i)] for i in range(1,m)]+[-E[a(0)][x] for x in range(m,n)]
        fixed.extend(-E[a(i)][a(j)] for i,j in combinations(range(1,m),2)
                     if (w[i-1],w[j-1])!=('U','W'))
        b=self.new()
        opt=set(opt)
        for g in range(m+1):
            pre=(c+g-1)%m; p=(g,0) in opt; t=(g,1) in opt
            for x in range(m,n):
                G=self.G[x,g]
                if not(p or t): self.s.add_clause([-b,-G])
                elif p!=t:
                    for i in range(1,m):
                        if (i<=pre)!=p: self.s.add_clause([-b,-G,-E[x][a(i)]])
        self.cache[w,c]=fixed+[b]
        return fixed+[b]

    def solve(self,r,budget):
        A=self.assumptions(r); self.s.conf_budget(budget)
        res=self.s.solve_limited(assumptions=A)
        if res is not True: return res,None
        pos=set(x for x in self.s.get_model() if x>0)
        val=lambda x:(abs(x) in pos)==(x>0)
        o=sorted(range(self.n),key=lambda j:sum(val(self.T[i][j]) for i in range(self.n) if i!=j))
        assert all(val(self.T[i][j]) for i,j in combinations(o,2))
        return True,[(i,j) for i,j in combinations(range(self.n),2) if val(self.E[o[i]][o[j]])]

def verify(n,edges):
    blue=set(edges); P=Q=C=0
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        P+=blue.isdisjoint(((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
        Q+=blue.isdisjoint(((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    for a,b,c,d in combinations(range(n),4):
        C+=all(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
    return P,Q,C
'''
print("Reusable standalone source (base85/zlib):",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
exec(src)
start=time.monotonic()
rows=branches()
print("reflection reps:",Counter(len(w) for w,c,o in rows),flush=True)
done={}
for d in (14,13):
    R=sorted((r for r in rows if len(r[0])==d),key=lambda r:(len(r[2]),r[1],r[0]))
    S=Search(d,n=d+3)
    for r in [R[0],R[-1]]:
        status,edges=S.solve(r,20000)
        counts=verify(d+3,edges) if edges is not None else None
        print("small test",d,d+3,r[:2],status,counts,flush=True)
        if edges is not None: assert counts==(0,0,0)
    S.s.delete()
    S=Search(d)
    print("full base",d,S.nv,len(S.cs),flush=True)
    stats=Counter()
    for i,r in enumerate(R):
        if time.monotonic()-start > (130 if d==14 else 266): break
        status,edges=S.solve(r,900)
        stats[str(status)]+=1
        if status is False: done[r[:2]]=1
        if i%15==0: print("sweep",d,i+1,dict(stats),round(time.monotonic()-start,1),flush=True)
        if edges is not None:
            counts=verify(24,edges)
            print("K24 BLUE",edges,"eight-sets",math.comb(24,8),"four-sets",math.comb(24,4),"counts",counts,flush=True)
            assert counts==(0,0,0)
            break
    print("degree",d,"attempt results",dict(stats),"unattempted",len(R)-sum(stats.values()),flush=True)
    S.s.delete()
    if stats['True']: break
print("UNSAT reps:",sorted(done),flush=True)
```
