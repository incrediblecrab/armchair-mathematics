```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import ceil
from time import monotonic
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

seed=(164,305,168,338,329,196,148,38,11)
t=3
fib=[[i for i in range(1 if g in (0,6) else t)] for g in range(9)]
f=[g for g,F in enumerate(fib) for _ in F]
I=[[i for i in range(len(f)) if f[i]==g] for g in range(9)]
n=len(f);u=I[1][0];v=I[5][0]; full=(1<<n)-1
X=sum(1<<i for i,g in enumerate(f) if g in (1,3,4,8))
S=(1<<I[0][0])|(1<<I[6][0])
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b

pool=IDPool();V=pool.id;F=[];add=F.append
a={(i,j):V() for i in range(n) for j in range(n)
   if i!=j and (f[i]==f[j] or seed[f[i]]>>f[j]&1)
   and ((f[i],f[j])!=(1,5) or (i,j)==(u,v))}
blocks=[[e for e in a if (f[e[0]],f[e[1]])==(g,b)]
        for g in range(9) for b in bits(seed[g])]
for es in blocks:add([a[e] for e in es])
o=[V() for _ in f];d=[V() for _ in f]
def atmost(xs,k,guard=[]):
    if len(xs)>k:F.extend(guard+cl for cl in CardEnc.atmost(xs,k,vpool=pool).clauses)
def atleast(xs,k,guard=[]):
    F.extend(guard+cl for cl in CardEnc.atleast(xs,k,vpool=pool).clauses)
def unary(xs,k):
    with ITotalizer(lits=list(xs),ubound=k,top_id=pool.top) as enc:
        pool.top=enc.top_id;F.extend(enc.cnf.clauses);return list(enc.rhs)
def conj(xs):
    b=V()
    for x in xs:add([-b,x])
    add([b]+[-x for x in xs]);return b
for i in range(n):
    for flag,vs in ((o[i],[z for (p,q),z in a.items() if p==i]),
                    (d[i],[z for (p,q),z in a.items() if q==i])):
        atleast(vs,3);atleast(vs,4,[-flag]);atmost(vs,3,[flag])
    add([o[i],d[i]])
add([o[u]]);add([d[v]])
h={};light={};L={};R={}
for e,ab in a.items():
    i,j=e;z=h[e]=conj([ab,o[i],d[j]])
    light[e]=conj([ab,-o[i],-d[j]])
    l=L[e]=[V() for _ in f];y=R[e]=[V() for _ in f];s=[V() for _ in f]
    add([-z,l[i]]);add([-z,y[j]])
    for k in range(n):
        add([-z,l[k],y[k],s[k]])
        for b,c in combinations((l[k],y[k],s[k]),2):add([-b,-c])
        for b in (l[k],y[k],s[k]):add([-b,z])
        if e==(u,v):add([l[k] if X>>k&1 else s[k] if S>>k&1 else y[k]])
    atmost(s,2)
    for (p,q),b in a.items():
        if (p,q)==e:continue
        if p==i:add([-b,-y[q]])
        elif q==j:add([-b,-l[p]])
        else:add([-b,-l[p],-y[q]])
    for k in range(n):
        if (i,k) in a and (k,j) in a:add([-z,-a[i,k],-a[k,j],s[k]])
    add([-z]+[l[k] for k in range(n) if k!=j and (i,k) in a])
    add([-z]+[y[k] for k in range(n) if k!=i and (k,j) in a])
for eps,side in ((0,R),(1,L)):
    for i in range(n):
        es=[e for e in a if e[eps]==i]
        for k in range(n):atmost([side[e][k] for e in es],1)
for i,j in combinations(range(n),2):
    common=[k for k in range(n) if (i,k) in a and (j,k) in a]
    for x,y in combinations(common,2):add([-h[i,x],-h[i,y],-h[j,x],-h[j,y]])
H=unary(h.values(),26);E=unary(light.values(),17)
for g in range(9):
    for i,j in combinations(I[g],2):
        if i in (u,v) or j in (u,v):continue
        # The role enumeration is already canonical. Break adjacency ties ONLY
        # if these two vertices have the same role.
        eq1=conj([o[i],o[j]]);eq2=conj([-o[i],-o[j]])
        eq3=conj([d[i],d[j]]);eq4=conj([-d[i],-d[j]])
        def sw(k):return j if k==i else i if k==j else k
        flag=V()
        for b in (eq1,eq2):
            for c in (eq3,eq4):add([-b,-c,flag])
        for (p,q),b in a.items():
            c=a[sw(p),sw(q)]
            if b==c:continue
            add([-flag,-b,c]);nxt=V()
            add([-flag,b,c,nxt]);add([-flag,-b,-c,nxt]);flag=nxt
# Short connectivity clauses, including cuts splitting one vertex from its fiber.
short=set()
for mf in range(1,511):
    xx=sum(1<<i for i in range(n) if mf>>f[i]&1); yy=full^xx
    cross=[(i,j,b) for (i,j),b in a.items() if xx>>i&1 and yy>>j&1]
    deg=sorted((sum(p==i or q==i for p,q,_ in cross) for i in range(n)),reverse=True)
    if len(cross)-sum(deg[:2])>9:continue
    for i,j in combinations(range(n),2):
        z=(1<<i)|(1<<j)
        if xx&~z and yy&~z:
            cl=tuple(b for p,q,b in cross if i not in (p,q) and j not in (p,q))
            if len(cl)<=9:short.add(cl)
F.extend(map(list,sorted(short)))
print("joint formula",n,pool.top,len(F),flush=True)

# P=0: outdegree 3; Q=1: indegree 3; R=2: both high.
def cases(mixed):
    opts=[]
    for g,idx in enumerate(I):
        if g not in mixed:
            ops=[(x,)*len(idx) for x in (0,1,2)]
        elif g in (1,5):
            ops=[(x,)+ys for x in range(3) for ys in combinations_with_replacement(range(3),2)
                 if len(set((x,)+ys))>1]
        else:
            ops=[ys for ys in combinations_with_replacement(range(3),3) if len(set(ys))>1]
        if g==1:ops=[ys for ys in ops if ys[0]!=0]
        if g==5:ops=[ys for ys in ops if ys[0]!=1]
        opts.append(ops)
    for ts in product(*opts):yield sum(ts,())

def filter_case(T):
    p=T.count(0);q=T.count(1);r=n-p-q
    if min(p,q)<4+r:return "role bound"
    base=max(p,q)+4*r;ell0=max(0,3-r)
    m=n+r
    hi=m-max(ceil(m/(n-6)),ceil((max(p,q)+r)/((n-5)//2)))
    if base+ell0>hi:return "profile"
    # The actual heavy forest refines the components of its allowed bipartite graph.
    ls=[i for i in range(n) if T[i]!=0];rs=[i for i in range(n) if T[i]!=1]
    parent={i:i for i in ls+[n+j for j in rs]}
    def find(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,j in a:
        if T[i]!=0 and T[j]!=1:
            x,y=find(i),find(n+j)
            if x!=y:parent[x]=y
    sizes=Counter(find(i) for i in parent);nl=Counter(find(i) for i in ls)
    nc=sum(max(ceil(sz/(n-6)),ceil(max(nl[k],sz-nl[k])/((n-5)//2))) for k,sz in sizes.items())
    hi=min(hi,m-nc)
    if base+ell0>hi:return "allowed forest"
    forced=sum(all(T[i]==0 and T[j]==1 for i,j in es) for es in blocks)
    outmin=sum(max(0,3-sum((i,j) in a and T[j]!=1 for j in range(n))) for i in range(n) if T[i]==0)
    inmin=sum(max(0,3-sum((i,j) in a and T[i]!=0 for i in range(n))) for j in range(n) if T[j]==1)
    if max(forced,outmin,inmin,ell0)+base>hi:return "light cap"
    # Sum per-vertex mandatory heavy degrees, also respecting mandatory quotient blocks.
    lt=sum(max(0,4-sum((i,j) in a and T[j]==1 for j in range(n))) for i in ls)
    rt=sum(max(0,4-sum((i,j) in a and T[i]==0 for i in range(n))) for j in rs)
    if max(lt,rt)>hi:return "heavy cap"
    return hi,hi-base

def inspect(sol):
    m=set(sol.get_model())
    A=[sum(1<<j for (p,j),z in a.items() if p==i and z in m) for i in range(n)]
    B=[sum(1<<i for i,row in enumerate(A) if row>>j&1) for j in range(n)]
    new=set();good=total=0
    for k in range(3):
        for ds in combinations(range(n),k):
            ss=sum(1<<i for i in ds);rem=full^ss
            root=rem&-rem;ok=True
            for flip,G in enumerate((A,B)):
                x=pending=root
                while pending:
                    b=0
                    for i in bits(pending):b|=G[i]
                    pending=b&~(x|ss);x|=pending
                y=rem^x
                if y:
                    ok=False
                    if flip:x,y=y,x
                    new.add(tuple(z for (p,q),z in a.items() if x>>p&1 and y>>q&1))
            good+=ok;total+=1
    if new:
        for cl in new:sol.add_clause(cl)
        return False
    assert (good,total)==(277,277)
    assert all(min(x.bit_count(),y.bit_count())>=3 and max(x.bit_count(),y.bit_count())>=4 for x,y in zip(A,B))
    assert all(any(A[i]>>j&1 for i,j in es) for es in blocks)
    W=[];heavy=[]
    for i,row in enumerate(A):
        for j in bits(row):
            if row.bit_count()==3:x=1<<i;ss=row^(1<<j)
            elif B[j].bit_count()==3:ss=B[j]^(1<<i);x=full^(ss|(1<<j))
            else:
                x=sum(1<<k for k,b in enumerate(L[i,j]) if b in m)
                y=sum(1<<k for k,b in enumerate(R[i,j]) if b in m)
                ss=full^(x|y);heavy.append((i,j))
            y=full^(x|ss)
            assert ss.bit_count()==2 and x>>i&1 and y>>j&1
            assert [(p,q) for p in bits(x) for q in bits(A[p]&y)]==[(i,j)]
            W.append((i,j,x,ss))
    assert (u,v,X,S) in W and (u,v) in heavy
    print("CERTIFIED",A,heavy,W,good,total,flush=True)
    return True

start=monotonic()
with Solver(name="cadical195",bootstrap_with=F) as solver:
    def run(T,bounds,budget):
        hi,ell=bounds
        ass=[o[i] if z else -o[i] for i,z in enumerate(T)]
        ass += [-d[i] if z==1 else d[i] for i,z in enumerate(T)]
        ass += [-H[hi],-E[ell]]
        while True:
            solver.conf_budget(budget)
            res=solver.solve_limited(assumptions=ass)
            if res is True and not inspect(solver):continue
            return res
    for mixed in [()]+[(g,) for g in (1,5,2,3,4,7,8)]:
        cnt=Counter();jobs=[]
        for T in cases(mixed):
            b=filter_case(T)
            if isinstance(b,str):cnt[b]+=1
            else:jobs.append((T,b))
        print("mixed",mixed,"filtered",dict(cnt),"SAT jobs",len(jobs),flush=True)
        todo=[]
        for j,(T,b) in enumerate(jobs):
            if monotonic()-start>235:
                todo.extend(jobs[j:]);break
            res=run(T,b,2400)
            if res is True:raise SystemExit
            if res is None:todo.append((T,b))
            else:cnt["SAT UNSAT"]+=1
        if not mixed:
            for budget in (12000,50000):
                new=[]
                for j,(T,b) in enumerate(todo):
                    if monotonic()-start>125:
                        new.extend(todo[j:]);break
                    res=run(T,b,budget)
                    if res is True:raise SystemExit
                    if res is None:new.append((T,b))
                    else:cnt["SAT UNSAT"]+=1
                todo=new
        print("mixed",mixed,"UNSAT jobs",cnt["SAT UNSAT"],"remaining",len(todo),
              "seconds",round(monotonic()-start,2),"first remaining",
              [(''.join(map(str,T)),b) for T,b in todo[:3]],flush=True)
        if monotonic()-start>235:break
```
