```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
from pysat.solvers import Solver

# Can the exclusion be certified using just two plane pencils and occupied
# line counts, without any rare-triangle clauses or other plane pencils?
def A(k):
    return {-1:[3*i-1 for i in range(-k,k+2)],
            0:[2*i-1 for i in range(-3*k-2,3*k+4) if i!=1],
            1:[3*i+1 for i in range(-k-1,k+1)], 2:[-1]}
X,Z=A(1),A(5)
S=[(x,y,z) for y in X for x in X[y] for z in Z[y]]
clock=monotonic()
sol=Solver(name="cadical195")
nv=len(S)
def new():
    global nv
    nv+=1
    return nv
def cl(*a): sol.add_clause(a)
T=new(); cl(T)
cache={}
def OR(xs):
    k=tuple(sorted(set(xs)))
    if not k: return -T
    if len(k)==1: return k[0]
    if k not in cache:
        r=cache[k]=new()
        cl(-r,*k)
        for v in k: cl(r,-v)
    return cache[k]
def even(vs,guard=T):
    s=set(); flip=False
    for v in vs:
        flip^=(v<0)
        if abs(v)==T: flip^=True
        else: s.symmetric_difference_update((abs(v),))
    a=sorted(s)
    if not a:
        if flip: cl(-guard)
        return
    x=a[0]
    for y in a[1:-1]:
        t=new()
        cl(x,y,-t); cl(-x,-y,-t); cl(x,-y,t); cl(-x,y,t)
        x=t
    if len(a)==1: cl(-guard,x if flip else -x)
    else:
        y=-a[-1] if flip else a[-1]
        cl(-guard,x,-y); cl(-guard,-x,y)
for j,H in ((0,X),(2,Z)):
    for y in H:
        for h in H[y]: cl(*(i for i,p in enumerate(S,1) if p[1]==y and p[j]==h))
even(range(1,len(S)+1))

def ratio(m):
    def divmod2(a,b):
        q=0
        while a and (s:=a.bit_length()-b.bit_length())>=0:
            q^=1<<s; a^=b<<s
        return q,a
    e,o=(sum(((m>>(2*i+j))&1)<<i for i in range(8)) for j in (0,1))
    a,b=e,o
    while b: a,b=b,divmod2(a,b)[1]
    return divmod2(e,a)[0],divmod2(o,a)[0]
def catalog(c):
    F=defaultdict(list)
    for i,(x,y,z) in enumerate(S,1): F[y,x+c*z].append(i)
    V={p:OR(f) for p,f in F.items()}
    H={y:sorted(h for Y,h in F if Y==y) for y in X}
    B,M=H[-1],H[0]
    assert H[1]==sorted(-h for h in B) and len(B)==15
    req=[sum(1<<B.index(x+c*z) for x,y,z in S if y==-1 and (x,z)[j]==k)
         for j,K in enumerate((X[-1],Z[-1])) for k in K]
    bs=set()
    for y,Y in combinations(sorted(H),2):
        for h in H[y]:
            for t in H[Y]:
                if (h-t)%(Y-y): assert (y,Y)==(-1,1)
                else: bs.add((h-t)//(Y-y))
    bs=sorted(bs,key=lambda b:(-abs(b),b))
    bit=lambda h:1<<(150+h)
    mid=sum(map(bit,M))
    top=[bit(H[2][0]+2*b) for b in bs]
    groups=defaultdict(list); pos={}; neg={}
    for m in range(1,1<<15):
        if all(r&m for r in req):
            groups[ratio(m)].append(m)
            pos[m]=sum(bit(h) for i,h in enumerate(B) if m>>i&1)
            neg[m]=sum(bit(-h) for i,h in enumerate(B) if m>>i&1)
    def ins(eq):
        while eq>1:
            j=eq.bit_length()-1
            if not rows[j]: rows[j]=eq; return True
            eq^=rows[j]
        return not eq
    sels={}
    for ms in groups.values():
        for u in ms:
            left=[pos[u]>>b if b>=0 else pos[u]<<-b for b in bs]
            for v in ms:
                rows=[0]*210
                ins(mid|((1+u.bit_count()+v.bit_count())&1))
                for b,l,t in zip(bs,left,top):
                    r=neg[v]<<b if b>=0 else neg[v]>>-b
                    o=l|r
                    if not ins(((o|t)&mid)|(((l&r).bit_count()+bool(t&o))&1)): break
                else:
                    g=sels[u,v]=new()
                    for i,h in enumerate(B):
                        for m,k in ((u,V[-1,h]),(v,V[1,-h])):
                            cl(-g,k if m>>i&1 else -k)
                    for h in M:
                        p=bit(h); j=p.bit_length()-1
                        if rows[j]:
                            for k in range(j+1,len(rows)):
                                if rows[k]&p: rows[k]^=rows[j]
                    for eq in filter(None,rows):
                        even([V[0,h] for h in M if bit(h)&eq]+([T] if eq&1 else []),g)
    assert len(sels)==64
    return B,sels
BL,L=catalog(-1); BR,R=catalog(1)
O=[(x,z,BL.index(x-z),BR.index(x+z)) for x,y,z in S if y==-1]
def covers(l,r):
    sub=[p for p in O if (l>>p[2])&(r>>p[3])&1]
    return [len({p[j] for p in sub}) for j in range(4)]==[4,12,l.bit_count(),r.bit_count()]
cases=[(l,r) for l in L for r in R if covers(l[0],r[0]) and covers(l[1],r[1])]
cases.sort(key=lambda t:sum(m.bit_count() for pair in t for m in pair))
assert len(cases)==557

D=defaultdict(lambda:defaultdict(set))
for (i,p),(j,q) in combinations(enumerate(S,1),2):
    a,b,c=(q[k]-p[k] for k in range(3))
    g=gcd(a,b,c)
    if (b,a,c)<(0,0,0): g=-g
    a,b,c=a//g,b//g,c//g
    x,y,z=p
    line=(b*x-a*y,b*z-c*y) if b else ((y,a*z-c*x) if a else (x,y))
    D[a,b,c][line].update((i,j))
stages=defaultdict(list)
for d,ls in D.items():
    pairs=sum(len(v)*(len(v)-1)//2 for v in ls.values())
    threshold=next(h for h in (8,16,40,120,100000) if h>=pairs) if d[1] else 200000
    stages[threshold].append(ls)

nd=0
for h,extra in sorted(stages.items()):
    for ls in extra:
        terms=[]
        for vs in ls.values():
            v=sorted(vs)
            terms.extend(-OR((-OR(v[:j]),-v[j])) for j in range(1,len(v)))
        even(terms)
    nd+=len(extra)
    remaining=[]; res=Counter()
    for j,(l,r) in enumerate(cases):
        sol.conf_budget(600 if h<=16 else 3000)
        ans=sol.solve_limited(assumptions=[L[l],R[r]])
        res[str(ans)]+=1
        if ans is False: cl(-L[l],-R[r])
        else: remaining.append((l,r))
        if monotonic()-clock>230:
            remaining.extend(cases[j+1:]); break
    cases=remaining
    print("chord cutoff",h,"cumulative directions",nd,"branch results",dict(res),
          "still open",len(cases),"seconds",round(monotonic()-clock,2),flush=True)
    if not cases or monotonic()-clock>230: break
print("unclosed examples",cases[:5])
sol.delete()
```
