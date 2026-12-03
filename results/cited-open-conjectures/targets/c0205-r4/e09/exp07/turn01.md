```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random

# P = 0..4 has (out,in)=(3,4); Q = 5..9 has (4,3).
# In the assembly every terminal has both semidegrees 4. A private
# heavy component meeting two terminal ports would form a cycle across
# two copies. Thus each component has at most one terminal port.
# If l counts P->Q arcs, there are 8+l heavy arcs per copy, at most 10.
# Strong private connectivity requires l>=1.
rng = Random(26014979)
trees = {1: [()]}
def bags(items, left, start=0):
    if left == 0:
        yield ()
        return
    for i in range(start, len(items)):
        s, obj = items[i]
        if s > left:
            break
        for rest in bags(items, left-s, i):
            yield (obj,) + rest
for n in range(2, 11):
    catalog = [(s,t) for s in range(1,n) for t in trees[s]]
    trees[n] = list(bags(catalog, n-1))

@lru_cache(None)
def parts(t):
    return (1 + sum(parts(c)[1] for c in t), sum(parts(c)[0] for c in t))

catalog = []
for m in range(1,11):
    for t in trees[m]:
        for color in (0,1):
            p,q = parts(t)[::1 if color == 0 else -1]
            if max(p,q) <= 5:
                for marked in (0,1):
                    catalog.append((m,p,q,color,marked,t))

def forests(start, p, q, free, mp, mq):
    if min(p,q,free,mp,mq)<0:
        return
    if free+mp+mq == 0:
        if p==q==0:
            yield ()
        return
    for i in range(start,len(catalog)):
        m,cp,cq,col,mark,t = catalog[i]
        if m > p+q-(free+mp+mq-1):
            break
        if cp>p or cq>q or (not mark and not free) or (mark and not (mq if col else mp)):
            continue
        for rest in forests(i,p-cp,q-cq,free-(1-mark),
                            mp-int(mark and not col),mq-int(mark and col)):
            yield ((col,mark,t),)+rest

def decode(F):
    nxt=[0,5]; parent={}; children={}; roots=[]
    def visit(t,c,par):
        v=nxt[c]; nxt[c]+=1
        parent[v]=par
        children[v]=[visit(ch,1-c,v) for ch in t]
        return v
    for col,marked,t in F:
        roots.append(visit(t,col,10 if marked else -1))
    return parent,children,roots

def budget(par,ch,roots):
    # A non-root vertex owns the edge to its parent. Its witness side U
    # is private: out-side for Q, in-side for P. Witnesses of its children
    # are disjoint and fit in U plus the two separators, excluding the
    # vertex itself and its nonheavy neighbors. Therefore
    # |U| >= 2 + sum_child(|U_child|-1).
    def lower(v):
        if not ch[v]:
            if par[v]==-1:
                return 0
            others=[i for i in range(5*(v//5),5*(v//5)+5) if i!=v]
            H=lambda u: set(ch[u]) | ({par[u]} if par[u]!=-1 else set())
            # Two other same-color vertices are required for size 3:
            # otherwise a low-out (dually low-in) vertex needs 3 light arcs.
            # Those two have identical heavy neighborhoods, empty or a
            # singleton different from the witness target. Unit terminal
            # ports within a polarity are distinct.
            for i,j in combinations(others,2):
                z=H(i)
                if z==H(j) and len(z)<=1 and 10 not in z and par[v] not in z:
                    return 3
            return 4
        return 2+sum(lower(w)-1 for w in ch[v])
    for v in roots:
        if par[v]==10:
            if lower(v)>10:
                return False
        elif sum(lower(w)-1 for w in ch[v])>5:
            return False
    return True

profiles=Counter(); survivors=defaultdict(list)
for ell in (1,2):
    # a=# terminal->P, b=# Q->terminal. The cuts at P (out) and Q (in)
    # imply b<=ell and a<=ell, respectively.
    for a in range(ell+1):
        for b in range(a,ell+1):  # reversal
            key=(ell,a,b)
            for F in forests(0,5,5,2-ell,a,b):
                profiles[key]+=1
                par,ch,roots=decode(F)
                if all(len(ch[v])+(par[v]!=-1)<=4 for v in par) and budget(par,ch,roots):
                    survivors[key].append(F)
print("rooted forest classes, before / after necessary bounds (a<=b):")
for key in sorted(profiles):
    print(key,profiles[key],len(survivors[key]))

@lru_cache(None)
def row_options(i,d):
    return tuple(combinations([j for j in range(5) if j!=i],d)) if 0<=d<=4 else ()
@lru_cache(None)
def completions(rows,cols):
    if not rows:
        return int(not any(cols))
    i=5-len(rows)
    ans=0
    for J in row_options(i,rows[0]):
        nc=tuple(c-(j in J) for j,c in enumerate(cols))
        if min(nc)>=0:
            ans+=completions(rows[1:],nc)
    return ans
def block(rows,cols,offset):
    rows,cols=tuple(rows),tuple(cols)
    if min(rows+cols)<0 or not completions(rows,cols):
        return None
    arcs=[]
    for i in range(5):
        ticket=rng.randrange(completions(rows[i:],cols))
        for J in row_options(i,rows[i]):
            nc=tuple(c-(j in J) for j,c in enumerate(cols))
            ways=completions(rows[i+1:],nc) if min(nc)>=0 else 0
            if ticket<ways:
                arcs.extend((offset+i,offset+j) for j in J); cols=nc
                break
            ticket-=ways
    return arcs

def sample(key,F):
    ell,a,b=key
    par,ch,roots=decode(F)
    heavy=[(max(v,w),min(v,w)) for v,w in par.items() if 0<=w<10]
    P,Q=list(range(5)),list(range(5,10))
    AP=rng.sample(P,3-b); BQ=rng.sample(Q,3-a)
    A=AP+[v for v in Q if par[v]==10]
    B=BQ+[v for v in P if par[v]==10]
    L=rng.sample([(i,j) for i in P for j in Q],ell)
    pp=block([3-(i in A)-sum(u==i for u,v in L) for i in P],
             [4-(i in B)-sum(v==i for u,v in heavy) for i in P],0)
    if pp is None: return
    qq=block([4-(i in A)-sum(u==i for u,v in heavy) for i in Q],
             [3-(i in B)-sum(v==i for u,v in L) for i in Q],5)
    if qq is None: return
    rng.shuffle(A); rng.shuffle(B)
    return pp+qq+heavy+L+[(u,10+i) for i,u in enumerate(A)]+[(10+i,v) for i,v in enumerate(B)]

ALL=(1<<13)-1
Slist=[sum(1<<i for i in S) for d in (0,1,2) for S in combinations(range(13),d)]
assert len(Slist)==92
def reach(adj,u,live):
    seen=fr=1<<u
    while fr:
        x=fr&-fr; fr-=x
        new=adj[x.bit_length()-1]&live&~seen
        seen|=new; fr|=new
    return seen

def check(E):
    V=[(i,j) for i in range(10,13) for j in range(10,13) if i!=j]
    f=[0]*13; r=[0]*13
    for u,v in E+V:
        f[u]|=1<<v; r[v]|=1<<u
    if reach(f,0,1023)!=1023 or reach(r,0,1023)!=1023:
        return "private failed",None
    for s in Slist:
        live=ALL^s
        u=(live&-live).bit_length()-1
        if reach(f,u,live)!=live or reach(r,u,live)!=live:
            return "augmented failed",None
    witnesses={}
    for u,v in E:
        f[u]^=1<<v
        for s in Slist:
            if not (s&((1<<u)|(1<<v))) and not (reach(f,u,ALL^s)&(1<<v)):
                witnesses[u,v]=s
                break
        f[u]^=1<<v
    return len(E)-len(witnesses),witnesses

hist=Counter(); best=None; bestE=None
pool=[(key,F) for key,Fs in survivors.items() for F in Fs]
if pool:
    for trial in range(2400):
        key,F=rng.choice(pool)
        E=sample(key,F)
        if E is None:
            hist["degree infeasible draw"]+=1
            continue
        score,W=check(E); hist[score]+=1
        if isinstance(score,int) and (best is None or score<best):
            best,bestE=score,sorted(E)
        if score==0:
            print("LOCAL CANDIDATE",sorted(E),"witness masks",sorted(W.items()))
            break
print("exact sample scores (# real arcs lacking a witness), including rejected draws:",hist)
print("best",best,"real arcs",bestE)
```
