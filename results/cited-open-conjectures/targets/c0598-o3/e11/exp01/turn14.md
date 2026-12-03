```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={};b2=[{},{}];b3={}
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
    # Two named representatives and a witness nonadjacent to both.
    if not h[5]&24:
        z=(key(h,range(3)),h[3]&7,h[4]&7,h[4]>>3&1)
        b3[z]=b3.get(z,0)|(1<<(h[5]&7))

def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))
def comps(h,A):
    a=[]
    while A:
        v=A&-A
        while True:
            w=v
            for i in bits(v):w|=A&h[i]
            if w==v:break
            v=w
        a.append(v);A &= ~v
    return a

class Node:
    def __init__(self,h,req,log):
        self.h=h;n=self.n=len(h);T=self.T=traces(h);nt=len(T);U=self.U=(1<<nt)-1
        self.s=Solver(name="g4");put=self.s.add_clause
        self.top=nt
        cols=self.cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
        ok=self.ok=[[U]*nt for _ in range(2)]
        for S in cb(range(n),4):
            k=key(h,S);gs=groups(U,cols,S)
            for e in range(2):
                f=[0]*16
                for a,b in b2[e].get(k,()):f[a]|=gs[b]
                for a,v in enumerate(f):
                    if v:
                        for i in bits(gs[a]):ok[e][i]&=~v
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-i-1,-j-1])
        R=self.R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
        R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
        C=self.C=list(cr(range(n),3)); idx=self.idx={c:i for i,c in enumerate(C)}
        nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
        M=self.M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
        full=(1<<(n+nt))-1; W=self.W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
        # Eliminate a double trace against any fully pinned alternating triple.
        for j,c in enumerate(C):
            if len(set(c))<3:continue
            A=mask(c)
            if any(h[i]&A for i in c):continue
            L=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
            for B in product(*L):
                b=mask(B)
                if any(h[i]&b for i in B):continue
                W[j]&=~mask(r for r in bits(W[j]) if ((h[r] if r<n else T[r-n])&b).bit_count()==2)
        sv=self.sv=[{r:self.var() for r in bits(w)} for w in W]
        self.req=req
        self.ds=[]
        for c,r in req:
            j=idx[c];put([sv[j][r]] if r in sv[j] else [])
            for k in M[j]:
                q=W[k]&R[r]
                if not q&((1<<n)-1):self.ds.append((C[k],q>>n))
        for row in sv:
            put(list(row.values()))
            for r,v in row.items():
                if r>=n:put([-v,r-n+1])
        self.moves=set()
        self.aux=[{} for _ in C]
        self.quads=[]
        self.edges={}
        self.tab3=[]
        if log:
            for S in cb(range(n),3):
                g=groups(U,cols,S);k=key(h,S)
                if not any(z[0]==k for z in b3):continue
                loc=tuple(sum(((t>>v)&1)<<i for i,v in enumerate(S)) for t in T)
                f={z[1:]:sum(g[a] for a in bits(b)) for z,b in b3.items() if z[0]==k}
                self.tab3.append((loc,f))
            for i in range(n):
                if not h[i]:
                    put([z+1 for z in bits(cols[i])]);self.ds.append((None,cols[i]))
            for size in (4,5,6):
                for S in cb(range(n),size):
                    A=mask(S); co=comps(h,A)
                    missed=mask(i for i,a in enumerate(h) if not (a|1<<i)&A)
                    u=U
                    for j in S:u &= ~cols[j]
                    if size==4:
                        self.quads.append((co,missed,u))
                    elif size==6:
                        if not missed and len(co)==1:
                            put([i+1 for i in bits(u)]);self.ds.append((None,u))
                    else:
                        for i,t in enumerate(T):
                            if missed&~t or not all(a&t for a in co):continue
                            put([-i-1]+[z+1 for z in bits(u&ok[0][i])])
        for c,r in req:
            if r in sv[idx[c]]:
                for k in M[idx[c]]:self.move(idx[c],r,k)

    def var(self):self.top+=1;return self.top

    def move(self,j,r,k):
        if j==k or (j,r,k) in self.moves:return
        self.moves.add((j,r,k))
        a=self.W[k]&self.R[r];aux=self.aux[k]
        if a not in aux:
            if a.bit_count()==1:aux[a]=self.sv[k][a.bit_length()-1]
            else:
                aux[a]=self.var()
                self.s.add_clause([-aux[a]]+[self.sv[k][z] for z in bits(a)])
        self.s.add_clause([-self.sv[j][r],aux[a]])

    def full(self):
        for j,row in enumerate(self.sv):
            for r in row:
                for k in self.M[j]:self.move(j,r,k)

    @lru_cache(maxsize=32000)
    def common(self,i,j,e):
        u=self.ok[0][i]&self.ok[0][j]
        for loc,f in self.tab3:u &= ~f.get((loc[i],loc[j],e),0)
        return u

    def cuts(self,model,limit):
        T=self.T;n=self.n;I=[i for i in range(len(T)) if i+1 in model];im=mask(I)
        count=0
        # The same two chosen representatives must satisfy all four-pin
        # connected-domination demands with one consistent value of their edge.
        for i,j in cb(I,2):
            z=self.edges.get((i,j))
            if z:e=int(z in model)
            else:e=int(not (self.ok[0][i]>>j&1))
            if not self.ok[e][i]>>j&1:continue
            a,b=T[i],T[j];ab=a|b
            for co,miss,u in self.quads:
                if miss&~ab or not all(d&ab for d in co):continue
                if not e and not any((d&a) and (d&b) for d in co):continue
                # With e=1 both representatives are connected, but an
                # isolated representative is possible with e=0 only if it
                # meets no component; the common-component test excludes it.
                good=u&self.common(i,j,e)
                if good&im:continue
                if not z:
                    z=self.var();self.edges[i,j]=z
                    for f in (0,1):
                        if not self.ok[f][i]>>j&1:
                            self.s.add_clause([-i-1,-j-1,-z if f else z])
                self.s.add_clause([-i-1,-j-1,-z if e else z]+[v+1 for v in bits(good)])
                count+=1
                break
            if count>=limit:return count
        return count

def base(y,z=None):
    h=add(add(cycle,42),64+y)
    q=[((1,2,3),5),((0,2,4),6),((1,3,5),7)]
    if z is not None:
        q.append(((0,1,6) if y==0 else (0,2,3),8))
        h=add(h,z)
    return h,q

# Audit which prior state actually makes each narrow response demand.
for y,dst in [(0,(0,1,6)),(21,(0,2,3))]:
    h,req=base(y);p=Node(h,req,False);p.full()
    k=p.idx[dst];row=p.sv[k]
    for c,r in req:
        if k not in p.M[p.idx[c]]:continue
        d=p.R[r]&p.W[k]
        vals=[z if z<8 else p.T[z-8] for z in bits(d) if p.s.solve(assumptions=[row[z]])]
        print("audit",y,"source",c,r,"destination",dst,"raw",d.bit_count(),"SAT-filtered",vals,flush=True)
    p.s.delete()

for y,z,tail in [(0,164,[0,265,1170,2084,5184]),(21,242,[0,489]),(21,242,[0,1001]),
                 (0,164,[0]),(21,242,[0])]:
    st=monotonic();h,q=base(y,z)
    tags=([None,(1,6,7),(0,5,6),(0,3,10),(0,1,2)] if y==0 else [None,(1,2,4)])
    for a,c in zip(tail,tags):
        if c is not None:q.append((c,len(h)))
        h=add(h,a)
    p=Node(h,q,True); stats=Counter();status="budget"
    for it in range(180):
        if monotonic()-st>43:break
        p.s.conf_budget(18000);res=p.s.solve_limited()
        if res is not True:
            status="UNSAT" if res is False else "conflict limit";break
        model={a for a in p.s.get_model() if a>0}
        ncuts=p.cuts(model,80);stats["two-rep cuts"]+=ncuts
        # Lazy ordinary game constraints; only implications violated in
        # the current model need to be added.
        active=[mask(r for r,v in row.items() if v in model) for row in p.sv]
        pre=[]
        for a in active:
            v=0
            for r in bits(a):v|=p.R[r]
            pre.append(v)
        gm=0
        for j,row in enumerate(active):
            for k in p.M[j]:
                for r in bits(row&~pre[k]):
                    p.move(j,r,k);gm+=1
                    if gm>=4000:break
                if gm>=4000:break
            if gm>=4000:break
        stats["game cuts"]+=gm
        if not ncuts and not gm:status="joint relaxation SAT";break
    print("case",y,z,tail,status,"rounds",it+1,"types",len(p.T),dict(stats),
          "seconds",round(monotonic()-st,2),flush=True)
    p.s.delete();p.common.cache_clear()
```
