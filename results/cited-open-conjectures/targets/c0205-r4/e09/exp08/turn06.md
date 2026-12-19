```python
from itertools import product, combinations
from collections import Counter
from math import ceil
from time import monotonic
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Specialize before CNF generation: only possible heavy arcs need shore variables.
seed=(164,305,168,338,329,196,148,38,11)
f=[g for g in range(9) for _ in range(1 if g in (0,6) else 3)]
n=len(f); full=(1<<n)-1
I=[[i for i in range(n) if f[i]==g] for g in range(9)]
u,v=I[1][0],I[5][0]
X=sum(1<<i for i,g in enumerate(f) if g in (1,3,4,8))
S=(1<<I[0][0])|(1<<I[6][0]);Y=full^(X|S)
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b
edges=[(i,j) for i in range(n) for j in range(n) if i!=j
       and (f[i]==f[j] or seed[f[i]]>>f[j]&1)
       and ((f[i],f[j])!=(1,5) or (i,j)==(u,v))]
edge_set=set(edges)
blocks={(g,b):[(i,j) for i,j in edges if (f[i],f[j])==(g,b)]
        for g in range(9) for b in bits(seed[g])}
out=[[j for j in range(n) if (i,j) in edge_set] for i in range(n)]
inc=[[i for i in range(n) if (i,j) in edge_set] for j in range(n)]
conn=set()
for mf in range(1,511):
    xx=sum(1<<i for i in range(n) if mf>>f[i]&1); yy=full^xx
    cross=[e for e in edges if xx>>e[0]&1 and yy>>e[1]&1]
    deg=sorted((sum(i in e for e in cross) for i in range(n)),reverse=True)
    if len(cross)-sum(deg[:2])>9:continue
    for i,j in combinations(range(n),2):
        ss=(1<<i)|(1<<j)
        if xx&~ss and yy&~ss:
            c=tuple(e for e in cross if i not in e and j not in e)
            if len(c)<=9:conn.add(c)
# In D-S, everyone on X reaches u inside X, and v reaches everyone on Y inside Y.
for shore,root,rev in ((X,u,False),(Y,v,True)):
    sub=shore^(1<<root)
    while sub:
        rem=shore^sub
        c=tuple((i,j) for i,j in edges if
                (rem if rev else sub)>>i&1 and (sub if rev else rem)>>j&1)
        if len(c)<=12:conn.add(c)
        sub=(sub-1)&(shore^(1<<root))

jobs=[];filtered=Counter()
for G in product(range(3),repeat=9):
    if G[1]==0 or G[5]==1:continue
    T=tuple(G[g] for g in f);p=T.count(0);q=T.count(1);r=T.count(2)
    if min(p,q)<4+r:filtered["role"]+=1;continue
    ls=[i for i in range(n) if T[i]!=0];rs=[j for j in range(n) if T[j]!=1]
    heavy=[(i,j) for i,j in edges if T[i]!=0 and T[j]!=1]
    parent={i:i for i in ls+[n+j for j in rs]}
    def find(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,j in heavy:parent[find(i)]=find(n+j)
    m=n+r;sizes=Counter(find(i) for i in parent);nl=Counter(find(i) for i in ls)
    hi=m-sum(max(ceil(sz/(n-6)),ceil(max(nl[k],sz-nl[k])/((n-5)//2)))
             for k,sz in sizes.items())
    cap=hi-4*r-max(p,q)
    low=max(0,3-r,sum(G[g]==0 and G[b]==1 for g,b in blocks),
            sum(max(0,3-sum(T[j]!=1 for j in out[i])) for i in range(n) if T[i]==0),
            sum(max(0,3-sum(T[i]!=0 for i in inc[j])) for j in range(n) if T[j]==1))
    if low>cap:filtered["light/forest"]+=1;continue
    if max(sum(max(0,4-sum(T[j]==1 for j in out[i])) for i in ls),
           sum(max(0,4-sum(T[i]==0 for i in inc[j])) for j in rs))>hi:
        filtered["heavy"]+=1;continue
    jobs.append((G,T,heavy,hi,low,cap))

def solve(job,budget):
    G,T,heavy,hi,low,cap=job
    p=T.count(0);q=T.count(1);r=T.count(2)
    pool=IDPool();V=pool.id;F=[];add=F.append
    a={e:V() for e in edges};hs=set(heavy)
    light=[a[i,j] for i,j in edges if T[i]==0 and T[j]==1]
    def bound(xs,k,lower=False):
        if (lower and k<=0) or (not lower and k>=len(xs)):return
        if (lower and k>len(xs)) or (not lower and k<0):add([]);return
        F.extend((CardEnc.atleast if lower else CardEnc.atmost)(xs,k,vpool=pool).clauses)
    def unary(xs,k):
        with ITotalizer(lits=xs,ubound=k,top_id=pool.top) as enc:
            pool.top=enc.top_id;F.extend(enc.cnf.clauses);return list(enc.rhs)
    for es in blocks.values():add([a[e] for e in es])
    for es in sorted(conn):add([a[e] for e in es])
    bound([a[e] for e in heavy],hi)
    bound(light,cap);bound(light,low,True)
    for eps,excap in ((0,hi-low-4*r-q),(1,hi-low-4*r-p)):
        excess=[]
        for i in range(n):
            xs=([a[i,j] for j in out[i]] if eps==0 else [a[j,i] for j in inc[i]])
            high=T[i]!=eps
            k=3+int(high);bound(xs,k,True)
            if high and excap>0:
                ys=unary(xs,4+excap)
                if len(ys)>4+excap:add([-ys[4+excap]])
                excess.extend(ys[4:4+excap])
            else:bound(xs,k)
        if excess:bound(excess,excap)
    # Anchor one required arc per independent pair of unlabelled fibers.
    pinned={u,v,I[0][0],I[6][0]}
    anchor={(u,v)}
    for g,b in sorted(blocks,key=lambda gb:(G[gb[0]]==0 or G[gb[1]]==1,gb)):
        if (len(I[g])>1 and any(i in pinned for i in I[g])) or (
            len(I[b])>1 and any(i in pinned for i in I[b])):continue
        i,j=I[g][0],I[b][0];anchor.add((i,j));pinned.update((i,j))
    for e in anchor:add([a[e]])
    for idx in I:
        for i,j in combinations([k for k in idx if k not in pinned],2):
            def sw(k):return j if k==i else i if k==j else k
            pref=[]
            for e in edges:
                b=a[e];c=a[sw(e[0]),sw(e[1])]
                if b==c:continue
                add(pref+[-b,c]);k=V()
                add(pref+[b,c,k]);add(pref+[-b,-c,k]);pref=[-k]
    L={};R={}
    for i,j in heavy:
        e=i,j;z=a[e]
        l=L[e]=[V() for _ in f];y=R[e]=[V() for _ in f];s=[V() for _ in f]
        add([-z,l[i]]);add([-z,y[j]])
        for k in range(n):
            add([-z,l[k],y[k],s[k]])
            for b,c in combinations((l[k],y[k],s[k]),2):add([-b,-c])
            for b in (l[k],y[k],s[k]):add([-b,z])
            if e==(u,v):add([l[k] if X>>k&1 else s[k] if S>>k&1 else y[k]])
        bound(s,2)
        for p0,q0 in edges:
            if (p0,q0)==e:continue
            if p0==i:add([-a[p0,q0],-y[q0]])
            elif q0==j:add([-a[p0,q0],-l[p0]])
            else:add([-a[p0,q0],-l[p0],-y[q0]])
        # Necessary support inside the shore after losing two separator vertices.
        for k in range(n):
            for side,nb,kmin,end in ((l,out[k],3+int(T[k]!=0),i),
                                     (y,inc[k],3+int(T[k]!=1),j)):
                ns=[side[b] for b in nb if b!=(j if side is l else i)]
                need=kmin-2-int(k==end)
                if need>=1:add([-side[k]]+ns)
                if need>=2:
                    for m0 in range(len(ns)):add([-side[k]]+ns[:m0]+ns[m0+1:])
            if e!=(u,v):
                # Choose the canonical reachable X. It is an SCC: every x
                # reaches i before it can first leave X, and i reaches every x.
                add([-l[k]]+[l[b] for b in inc[k] if b!=j])
        for (g,b),es in blocks.items():
            if (f[i],f[j])!=(g,b):
                add([-l[k] for k in I[g]]+[-y[k] for k in I[b]])
    for eps,side in ((0,R),(1,L)):
        for i in range(n):
            es=[e for e in heavy if e[eps]==i]
            for k in range(n):
                for b,c in combinations([side[e][k] for e in es],2):add([-b,-c])
    for i,j in combinations(range(n),2):
        for x,y in combinations([k for k in out[i] if (i,k) in hs and (j,k) in hs],2):
            add([-a[i,x],-a[i,y],-a[j,x],-a[j,y]])
    with Solver(name='cadical195',bootstrap_with=F) as s:
        while True:
            s.conf_budget(budget)
            res=s.solve_limited()
            if res is not True:return res
            model=set(s.get_model())
            A=[sum(1<<j for j in out[i] if a[i,j] in model) for i in range(n)]
            B=[sum(1<<i for i in inc[j] if a[i,j] in model) for j in range(n)]
            new=set();good=total=0
            for k in range(3):
                for ds in combinations(range(n),k):
                    ss=sum(1<<b for b in ds);rem=full^ss;ok=True
                    for flip,adj in enumerate((A,B)):
                        x=z=rem&-rem
                        while z:
                            c=0
                            for b in bits(z):c|=adj[b]
                            z=c&~(x|ss);x|=z
                        y=rem^x
                        if y:
                            ok=False
                            if flip:x,y=y,x
                            new.add(tuple(a[i,j] for i,j in edges if x>>i&1 and y>>j&1))
                    good+=ok;total+=1
            if new:
                for cl in new:s.add_clause(cl)
                continue
            assert (good,total)==(277,277)
            assert all(min(x.bit_count(),y.bit_count())>=3 and max(x.bit_count(),y.bit_count())>3
                       for x,y in zip(A,B))
            assert all(any(A[i]>>j&1 for i,j in es) for es in blocks.values())
            W=[];crit=[]
            for i,row in enumerate(A):
                for j in bits(row):
                    if row.bit_count()==3:x=1<<i;ss=row^(1<<j)
                    elif B[j].bit_count()==3:ss=B[j]^(1<<i);x=full^(ss|(1<<j))
                    else:
                        x=sum(1<<k for k,b in enumerate(L[i,j]) if b in model)
                        y=sum(1<<k for k,b in enumerate(R[i,j]) if b in model)
                        ss=full^(x|y);crit.append((i,j))
                    y=full^(x|ss)
                    assert not x&ss and ss.bit_count()==2 and x>>i&1 and y>>j&1
                    assert [(b,c) for b in bits(x) for c in bits(A[b]&y)]==[(i,j)]
                    W.append((i,j,x,ss))
            assert (u,v,X,S) in W and (u,v) in crit
            print("CERTIFIED",A,crit,W,good,total,flush=True)
            return True

print("t=3 homogeneous","filtered",dict(filtered),"jobs",len(jobs),"connectivity clauses",len(conn),flush=True)
start=monotonic();unsat=[];todo=jobs
for budget in (3500,18000,75000):
    rem=[]
    for i,job in enumerate(todo):
        if monotonic()-start>252:
            rem.extend(todo[i:]);break
        res=solve(job,budget)
        if res is True:raise SystemExit
        if res is False:unsat.append(''.join(map(str,job[0])))
        else:rem.append(job)
    todo=rem
    print("budget",budget,"UNSAT",len(unsat),"unresolved",len(todo),"seconds",round(monotonic()-start,2),flush=True)
    if not todo or monotonic()-start>252:break
print("UNSAT fiber-role words",sorted(unsat),"remaining",[''.join(map(str,j[0])) for j in todo],flush=True)
```
