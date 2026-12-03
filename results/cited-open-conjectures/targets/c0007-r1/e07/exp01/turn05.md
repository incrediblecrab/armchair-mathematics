```python
from itertools import combinations
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

# Cover every placement with maximal p=8 at once. For EACH red pair i,j
# in [1,8], contract just {i,j} to a new minimum before S=[9,25],
# deleting the other six prefix vertices. Its blue row is the union.
# A blue AP6 lifts since its minimum has degree one. A red K4 either
# lies in S or lifts to a red K5. Thus 58 <= m_S + union_size <= 62.
# The union of ALL prefix rows also preserves AP6-freeness.
V=tuple(range(1,26))
P=V[:8]
S=V[8:]
E=tuple(combinations(V,2))
pool=IDPool()
T=pool.id()
F=-T
C=[[T]]
B={e:pool.id() for e in E}
memo={}
def cl(*l):
    a=set(l)
    if T in a or any(-x in a for x in a): return
    a.discard(F)
    C.append(sorted(a,key=abs))
def OR(it):
    a=set(it)
    if T in a or any(-x in a for x in a): return T
    a.discard(F)
    if not a: return F
    if len(a)==1: return a.pop()
    k=tuple(sorted(a))
    if k not in memo:
        z=memo[k]=pool.id()
        C.append([-z,*k])
        C.extend([[z,-x] for x in k])
    return memo[k]
def AND(it): return -OR(-x for x in it)
def red(q): return AND(-B[e] for e in combinations(q,2))

# Exact sorting networks; unary[k-1] means count >= k.
def sortbits(x):
    def cmp(a,b):
        if a==F or b==T: return b,a
        if b==F or a==T: return a,b
        return OR([a,b]),AND([a,b])
    def merge(a):
        if len(a)==1: return a
        h=len(a)//2
        w=[cmp(i,j) for i,j in zip(a[:h],a[h:])]
        return merge([i for i,j in w])+merge([j for i,j in w])
    def net(a):
        if len(a)==1: return a
        h=len(a)//2
        return merge(net(a[:h])+net(a[h:])[::-1])
    if not x: return []
    return net(x+[F]*((1<<(len(x)-1).bit_length())-len(x)))[:len(x)]
def ge(u,k):
    return T if k<=0 else F if k>len(u) else u[k-1]

start=monotonic()
for q in combinations(S,4): cl(*(B[e] for e in combinations(q,2)))
for q in combinations(V,5):
    if q[1]<=8: cl(*(B[e] for e in combinations(q,2)))
cl(*(red((8,)+q) for q in combinations(S,3)))

def scan(X,d):
    Y={}
    for v in V:
        line=[e for e in E if e[0 if d[0]=='r' else 1]==v]
        if d[1]=='-': line.reverse()
        w=F
        for e in line:
            Y[e]=w
            w=OR([w,X[e]])
    return Y
def step(X,d,base):
    Y=scan(X,d)
    return {e:AND([Y[e],base[e]]) for e in E}

I=[B]
for d in ('r+','c-','r+','c-'): I.append(step(I[-1],d,B))
for x in I[4].values(): cl(-x)
for dirs in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
    X=B
    slots=[]
    for h,d in enumerate(dirs):
        a=0 if d[0]=='r' else 1
        slots.extend(OR(X[e] for e in E if e[a]==v) for v in V)
        if h<3: X=step(X,d,X)
    slots=[x for x in slots if x!=F]
    assert len(slots)==90
    cl(-ge(sortbits([-x for x in slots]),4))

for domain,ks in ((V,(3,4)),(S,(2,3))):
    for k in ks:
        cut=F
        for t in domain:
            cut=OR([cut,*(red(q+(t,)) for q in combinations([v for v in domain if v<t],k-1))])
            # Global W-heads with row >t are red to all of domain up to t.
            H=[OR(I[3][b,j] for b in range(t+1,j)) for j in V if j>t]
            room=(4 if domain==V else 3)-k
            if room==0:
                for x in H: cl(-cut,-x)
            else:
                cl(-cut,-ge(sortbits(H),6))
                for (i,x),(j,y) in combinations(zip(range(t+1,26),H),2):
                    cl(-cut,-x,-y,B[i,j])

for v in V:
    ds=sortbits([B[e] for e in E if v in e])
    cl(ge(ds,6))
    cl(-ge(ds,17))  # m<=90; deleting v leaves >=74 blue edges.
sp=sortbits([B[e] for e in combinations(S,2)])
pp=sortbits([B[e] for e in combinations(P,2)])
cross=sortbits([B[i,j] for i in P for j in S])
tri=OR(red(q) for q in combinations(P,3))
cl(-ge(pp,23),tri) if False else None
cl(tri,ge(pp,12))   # A triangle-free prefix of eight has >=12 blue edges.
SG={j:sortbits([B[e] for e in combinations(S,2) if j in e]) for j in S}
for j in S: cl(ge(SG[j],4))
covered={j:OR(B[i,j] for i in P) for j in S}
cu=sortbits(list(covered.values()))
for j in S:
    for b in S:
        if b<j: cl(-covered[j],-I[3][b,j])
cl(-tri,ge(cu,12))
cl(ge(cu,5))   # P contains a red edge and its uncovered columns avoid a red triangle.
pairrows=[]
for i,h in combinations(P,2):
    row={j:OR([B[i,j],B[h,j]]) for j in S}
    u=sortbits(list(row.values()))
    pairrows.append((B[i,h],u))
    cl(B[i,h],ge(u,5))
    for j in S:
        # A red neighbour of the contracted root has at most twelve
        # red neighbours in the 18-vertex red-K4-free contraction.
        cl(B[i,h],row[j],ge(SG[j],5))
for q in combinations(P,3):
    u=sortbits([OR(B[i,j] for i in q) for j in S])
    cl(-red(q),ge(u,12))

# Case-specific units on shared exact counters, including the total budget.
G={}
for m in range(47,59):
    g=G[m]=pool.id()
    cl(-g,ge(sp,m)); cl(-g,-ge(sp,m+1))
    cl(-g,-ge(cu,63-m))
    for x,u in pairrows: cl(-g,x,ge(u,58-m))
    for a in range(29):
        cl(-g,-ge(pp,a),-ge(cross,91-m-a))
        cl(-g,ge(pp,a+1),ge(cross,87-m-a))

def rup(units,proof):
    with Solver(name='m22',bootstrap_with=C) as v:
        for x in units: v.add_clause([x])
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d': continue
            a=list(map(int,w))
            assert a.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in a])
            if ok: return False,n
            n+=1
            v.add_clause(a)
            if not a: return True,n
        return not v.propagate()[0],n

def count(model):
    pos={x for x in model if x>0}
    blue={e for e,x in B.items() if x in pos}
    mask=sum(1<<i for i,e in enumerate(E) if e not in blue)
    r=sum(all(e not in blue for e in combinations(q,2)) for q in combinations(V,5))
    b=sum({(a,f),(b,f),(b,e),(c,e),(c,d)}<=blue for a,b,c,d,e,f in combinations(V,6))
    return hex(mask),len(blue),r,b

print("p=8; all",len(tuple(combinations(S,3))),"placements jointly;",
      pool.top,"vars",len(C),"clauses",flush=True)
checked=[]
pending=[]
for m in range(58,46,-1):
    for hastri in (True,False):
        units=[G[m],tri if hastri else -tri]
        if monotonic()-start>235:
            pending.append((m,hastri)); continue
        with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
            for x in units: s.add_clause([x])
            s.conf_budget(22000)
            res=s.solve_limited()
            if res is True:
                cert=count(s.get_model())
                print("SAT",m,hastri,cert,flush=True)
                assert cert[-2:]==(0,0)
                raise SystemExit
            if res is None:
                pending.append((m,hastri))
                print("UNKNOWN",m,hastri,flush=True)
            else:
                valid,steps=rup(units,s.get_proof() or [])
                assert valid,(m,hastri,steps)
                checked.append((m,hastri))
                print("checked UNSAT",m,hastri,"RUP additions",steps,flush=True)
print("checked",checked,"unresolved",pending,flush=True)
```
