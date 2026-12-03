```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import reduce, lru_cache
from operator import or_, and_
from pysat.solvers import Solver
from pysat.card import CardEnc

A=[14338,1989,8242,16368,5644,2444,10,4138,4138,2074,2074,1577,409,13]
n=len(A)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
def induced_path(S):
    ds=[(A[j]&S).bit_count() for j in bits(S)]
    if sorted(ds)!=[1,1]+[2]*(len(ds)-2):return False
    R=S&-S
    while True:
        t=R|(reduce(or_,(A[j] for j in bits(R)),0)&S)
        if t==R:return R==S
        R=t
def pc(k):
    return sum(induced_path(sum(1<<j for j in T)) for T in combinations(range(n),k))
print("Patch: degrees, P5 and P6 subsets:",[m.bit_count() for m in A],pc(5),pc(6))
assert all(not(A[i]>>i&1) and all(A[i]>>j&1==A[j]>>i&1 for j in range(n)) for i in range(n))
pairs=list(combinations(range(5),2))
F={}
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    e={tuple(sorted(q)) for q in zip(p,p[1:])}
    f=sum(1<<i for i,q in enumerate(pairs) if q in e)
    F.setdefault(f,set()).add(sum(1<<i for i in range(5) if (i,5) in e))
local=[]
for T in combinations(range(n),5):
    g=sum(1<<k for k,(i,j) in enumerate(pairs) if A[T[i]]>>T[j]&1)
    if g in F:
        S=sum(1<<j for j in T)
        local.extend((S,sum(1<<T[j] for j in bits(t))) for t in F[g])
R=[m for m in range(1,1<<n) if not m&8 and m.bit_count()<=10
   and all(A[j].bit_count()<10 for j in bits(m)) and not any(m&S==t for S,t in local)]
univ=(1<<len(R))-1
col=[sum(1<<j for j,m in enumerate(R) if m>>p&1) for p in range(n)]
N=[a|1<<j for j,a in enumerate(A)]
C=list(combinations_with_replacement(range(n),3));ix={d:i for i,d in enumerate(C)}
root=ix[0,1,2]
succ=[sorted({ix[tuple(sorted(t))] for t in product(*(bits(N[p]) for p in c))}) for c in C]
safe=[((1<<n)-1)&~(N[a]|N[b]|N[c]) for a,b,c in C]
ar=[univ&~(col[a]|col[b]|col[c]) for a,b,c in C]
ex=[sum(1<<j for j,h in enumerate(col) if v&h) for v in ar]
hist=[safe]
while True:
    reach=[x|reduce(or_,(N[w] for w in bits(m)),0) for x,m in zip(ex,hist[-1])]
    W=[m&reduce(and_,(reach[t] for t in succ[d])) for d,m in enumerate(safe)]
    if W==hist[-1]:break
    hist.append(W)
rank=next(i for i,W in enumerate(hist) if not W[root]&8)
@lru_cache(None)
def proof(d,w,k):
    assert not hist[k][d]>>w&1 and safe[d]>>w&1
    best=None
    for t in succ[d]:
        if ex[t]>>w&1 or N[w]&hist[k-1][t]:continue
        ww=list(bits(N[w]&safe[t]))
        sub=[proof(t,j,k-1) for j in ww]
        val=(1+sum(e[0] for e in sub),t)
        if best is None or val<best[0]:best=(val,[(C[d],w,C[t],ww)]+sum((e[1] for e in sub),[]))
    return best[0][0],best[1]
print("Compatible rows, root rank, fixed-point sizes:",len(R),rank,[sum(m.bit_count() for m in h) for h in hist])
print("Minimum-node depth-bounded capture tree (current triple, robber, next triple, all safe on-patch replies):",proof(root,3,rank))

# An obligation (D,w,T) needs an outside row containing w and avoiding T.
# Remove weaker obligations; their covering candidate rows contain those of a stronger one.
ob={}
for d in succ[root]:
    for w in bits(safe[d]&N[3]):
        choices={}
        for t in succ[d]:
            if safe[t]&N[w]:continue
            f=ar[t]&col[w]
            choices.setdefault(f,t)
        keep=[]
        for f,t in sorted(choices.items(),key=lambda z:(z[0].bit_count(),z[1])):
            if not any((g&f)==g for g,_ in keep):keep.append((f,t))
        ob[d,w]=keep

def shrink(sol,core):
    c=list(core)
    for x in core:
        if x not in c:continue
        u=[p for p in c if p!=x]
        if not sol.solve(assumptions=u):c=u
    return c

s=Solver(name="g4"); top=len(R)
def var():
    global top
    top+=1
    return top
meaning={}
kg={}
for j in range(n):
    vs=[i+1 for i in bits(col[j])]
    if len(vs)<=10-A[j].bit_count():continue
    sw=var();kg[j]=sw;meaning[sw]=("capacity",j,10-A[j].bit_count())
    enc=CardEnc.atmost(vs,bound=10-A[j].bit_count(),top_id=top)
    top=max(top,enc.nv)
    for c in enc.clauses:s.add_clause([-sw,*c])
dg={};tg={}
for d in succ[root]:
    h=var();dg[d]=h;meaning[h]=("opening",C[d])
    opts=[]
    for w in bits(safe[d]&N[3]):
        g=var();opts.append(g)
        for f,t in ob[d,w]:
            a=var();tg[d,w,t]=a;meaning[a]=("threat",C[d],w,C[t])
            s.add_clause([-a,-g,*(i+1 for i in bits(f))])
    s.add_clause([-h,*opts])
basis=list(kg.values())+list(dg.values());threats=list(tg.values())
if not s.solve(assumptions=basis+threats):
    # First minimize participating openings/degrees, then concrete threats.
    c=[z for z in s.get_core() if z in basis]
    for z in c[:]:
        h=[x for x in c if x!=z]
        if not s.solve(assumptions=h+threats):c=h
    assert not s.solve(assumptions=c+threats)
    core=shrink(s,s.get_core())
    print("Two rounds already impossible with capacity sharing alone. Irredundant reason:")
    for z in sorted(core):
        print(meaning[z])
    active=set(core)
    for d,w,t in tg:
        if tg[d,w,t] not in active:continue
        masks=[R[j] for j in bits(ar[t]&col[w])]
        print("Required row menu",C[d],w,C[t],"size",len(masks),"intersection",
              tuple(bits(reduce(and_,masks,(1<<n)-1))),"rows",masks if len(masks)<=20 else "omitted")
else:
    M=set(s.get_model())
    print("Two-round common capacitated selection (not yet a joint P6 check):",
          [m for j,m in enumerate(R,1) if j in M])
s.delete()
```
