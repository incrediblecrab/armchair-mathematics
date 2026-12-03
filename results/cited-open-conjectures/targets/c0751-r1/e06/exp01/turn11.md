```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from time import monotonic
from pysat.solvers import Solver

def axis(k):
    return {-1:[3*i-1 for i in range(-k,k+2)],
            0:[2*i-1 for i in range(-3*k-2,3*k+4) if i!=1],
            1:[3*i+1 for i in range(-k-1,k+1)],2:[-1]}
X,Z=axis(1),axis(5)
S=[(x,y,z) for y in X for x in X[y] for z in Z[y]]
clock=monotonic()
sol=Solver(name="cadical195")
n=len(S)
def new():
    global n
    n+=1
    return n
def cl(*v): sol.add_clause(v)
T=new(); cl(T)
cache={}
def union(v):
    k=tuple(sorted(set(v)))
    if not k: return -T
    if len(k)==1: return k[0]
    if k not in cache:
        r=cache[k]=new()
        cl(-r,*k)
        for i in k: cl(r,-i)
    return cache[k]
def meet(v,w): return -union((-v,-w))
def even(v,g=T):
    flip=False; odd=set()
    for i in v:
        flip^=(i<0)
        if abs(i)==T: flip^=True
        else: odd.symmetric_difference_update((abs(i),))
    a=sorted(odd)
    if not a:
        if flip: cl(-g)
        return
    x=a[0]
    for y in a[1:-1]:
        t=new()
        cl(x,y,-t); cl(-x,-y,-t); cl(x,-y,t); cl(-x,y,t)
        x=t
    if len(a)==1: cl(-g,x if flip else -x)
    else:
        y=-a[-1] if flip else a[-1]
        cl(-g,x,-y); cl(-g,-x,y)
for j,H in ((0,X),(2,Z)):
    for y,vals in H.items():
        for h in vals:
            cl(*(i for i,p in enumerate(S,1) if p[1]==y and p[j]==h))

def proj(a,c):
    f=defaultdict(list)
    for i,(x,y,z) in enumerate(S,1): f[y,a*x+c*z].append(i)
    return {p:union(ids) for p,ids in f.items()}

def ratkey(u):
    # Reduced ratio of odd/even coefficient polynomials, as integer bitsets.
    def rem(a,b):
        while a and a.bit_length()>=b.bit_length():
            a ^= b<<(a.bit_length()-b.bit_length())
        return a
    def quo(a,b):
        q=0
        while a:
            d=a.bit_length()-b.bit_length()
            assert d>=0
            q ^= 1<<d; a ^= b<<d
        return q
    v,w=[sum(((u>>(2*i+j))&1)<<i for i in range(8)) for j in (0,1)]
    a,b=v,w
    while b: a,b=b,rem(a,b)
    return quo(v,a),quo(w,a)

def catalog(c):
    V=proj(1,c)
    B=sorted(h for y,h in V if y==-1)
    M=sorted(h for y,h in V if y==0)
    assert len(B)==15 and len(M)==47
    heights={y:sorted(h for Y,h in V if Y==y) for y in X}
    bs=set()
    for y,Y in combinations(sorted(X),2):
        for h in heights[y]:
            for H in heights[Y]:
                if (h-H)%(Y-y): assert (y,Y)==(-1,1)
                else: bs.add((h-H)//(Y-y))
    bs=sorted(bs,key=lambda b:-abs(b))
    groups=defaultdict(list)
    need=[sum(1<<B.index(x+c*z) for x,Y,z in S if Y==-1 and (x,z)[j]==k)
          for j,ks in enumerate((X[-1],Z[-1])) for k in ks]
    bit=lambda h:1<<(150+h)
    mid=sum(bit(h) for h in M)
    pos,neg={},{}
    for u in range(1,1<<15):
        if all(u&r for r in need):
            groups[ratkey(u)].append(u)
            pos[u]=sum(bit(h) for i,h in enumerate(B) if u>>i&1)
            neg[u]=sum(bit(-h) for i,h in enumerate(B) if u>>i&1)
    def ins(eq):
        while eq>1:
            j=eq.bit_length()-1
            if not rows[j]: rows[j]=eq; return True
            eq^=rows[j]
        return not eq
    sels={}
    apex=heights[2][0]
    for U in groups.values():
        for u in U:
            lhs=[pos[u]>>b if b>=0 else pos[u]<<-b for b in bs]
            for v in U:
                rows=[0]*210
                ins(mid|((1+u.bit_count()+v.bit_count())%2))
                for b,l in zip(bs,lhs):
                    r=neg[v]<<b if b>=0 else neg[v]>>-b
                    o=l|r; t=bit(apex+2*b)
                    if not ins(((o|t)&mid)|(((l&r).bit_count()+bool(t&o))%2)): break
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
def covered(l,r):
    v=[p for p in O if (l>>p[2])&(r>>p[3])&1]
    return [len({p[j] for p in v}) for j in range(4)]==[4,12,l.bit_count(),r.bit_count()]
cases=[(l,r) for l in L for r in R if covered(l[0],r[0]) and covered(l[1],r[1])]
cases.sort(key=lambda t:sum(m.bit_count() for pair in t for m in pair))
assert len(cases)==557

# Independent, smaller exclusion attempt: no secant equations, no triangle
# exclusions, no polynomial constraints beyond the two pencil catalogs.
# Each other pencil is encoded directly from its projection counts.
def pencil(a,c):
    f=proj(a,c)
    even(f.values())
    lines=defaultdict(lambda:defaultdict(set))
    for (y,h),(Y,H) in combinations(sorted(f),2):
        if y!=Y:
            p,q=h-H,Y-y
            d=gcd(p,q); p//=d; q//=d
            lines[p,q][q*h+p*y].update((f[y,h],f[Y,H]))
    for ls in lines.values():
        loss=[]
        for vs in ls.values():
            order=sorted(vs)
            for i in range(1,len(order)):
                loss.append(meet(union(order[:i]),order[i]))
        even(loss)
    return len(lines)

for pencils,budget in [(((2,-1),(2,1)),600), (((1,-2),(1,2)),600),
                       (((3,-1),(3,1)),800), (((4,-1),(4,1)),800),
                       (((3,-2),(3,2)),2000), (((5,-1),(5,1)),2500)]:
    if not cases: break
    ds=[pencil(a,c) for a,c in pencils]
    counts=Counter(); remaining=[]
    for j,(l,r) in enumerate(cases):
        sol.conf_budget(budget)
        ans=sol.solve_limited(assumptions=[L[l],R[r]])
        counts[str(ans)]+=1
        if ans is False: cl(-L[l],-R[r])
        else: remaining.append((l,r))
        if monotonic()-clock>235:
            remaining.extend(cases[j+1:]); break
    cases=remaining
    print("added",pencils,"critical b",ds,"branch results",dict(counts),
          "still open",len(cases),"vars",n,"seconds",round(monotonic()-clock,2),flush=True)
    if monotonic()-clock>235: break
print("unclosed examples",cases[:5])
sol.delete()
```
