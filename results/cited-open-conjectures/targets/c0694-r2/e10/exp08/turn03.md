```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

I=tuple(range(25))
K=(0,1,3,11,12)
L=(2,4,6,7,14)
U=tuple(range(15))
V=tuple(range(15,25))
F=tuple(sorted(set(U)-set(K)-set(L)))
def prod(p,q): return tuple(q[i] for i in p)
def inv(p): return tuple(p.index(i) for i in range(len(p)))
def length(p):
    seen=set()
    n=len(p)
    for x in range(len(p)):
        if x not in seen:
            n-=1
            while x not in seen:
                seen.add(x)
                x=p[x]
    return n
def add(x,y): return (x%5+y%5)%5+5*((x//5+y//5)%5)
def mul(x,y): return (x%5*(y%5)+2*(x//5)*(y//5))%5+5*((x%5*(y//5)+(x//5)*(y%5))%5)
def embed(p,Q):
    r=list(I)
    for i,x in enumerate(Q): r[x]=Q[p[i]]
    return tuple(r)
A=[p for p in permutations(range(5)) if length(p)%2==0]
J=[embed(a,K) for a in A]
Z=[embed(a,L) for a in A]
Ginv=[[inv(prod(j,z)) for z in Z] for j in J]
D=[tuple((a*(x%7)+b)%7+7*(x//7) if x<14 else x for x in I)
   for a in range(1,7) for b in range(7)]
u=(1,0)+I[2:]
P=[prod(d,u) for d in D]
H=[tuple(add(mul(a,x),b) for x in I)
   for a in sorted({mul(i,i) for i in I[1:]}) for b in I]
assert len(H)==300 and len(set(H))==300
Hn=np.array([h for h in H if h!=I],dtype=np.uint8)
classes=np.array([0 if x in K else 1 if x in L else 2 if x in V else 3+x for x in I])
jk=np.array(J)[:,K]
zl=np.array(Z)[:,L]
# For p=P1*h*P2^-1, seek dist(p,g*rho)<=4 with g in A5^2,
# rho an arbitrary even permutation of V. The product of two
# differently phased centers can conflict only at this distance.
def project(w):
    seen=set()
    cycles_U=0
    for x in U:
        if x not in seen:
            y=x
            only_U=True
            while y not in seen:
                seen.add(y)
                only_U &= y<15
                y=w[y]
            cycles_U+=only_U
    v=[]
    for x in V:
        y=w[x]
        while y<15: y=w[y]
        v.append(y-15)
    return 15-cycles_U,tuple(v)
def ball(p,k):
    curr={p}
    seen={p}
    for _ in range(k):
        nxt=set()
        for v in curr:
            for i,j in combinations(range(10),2):
                r=list(v)
                r[i],r[j]=r[j],r[i]
                nxt.add(tuple(r))
        curr=nxt-seen
        seen.update(curr)
    return seen

screen=Counter()
mins=Counter()
balls=set()
example={}
for p1 in P:
    h1=Hn[:,p1]
    for p2 in P:
        p=np.array(inv(p2),dtype=np.uint8)[h1]
        cand=p[np.count_nonzero(classes[p]!=classes,axis=1)<=8]
        screen['block_pass']+=len(cand)
        for q in cand:
            base=np.count_nonzero(q[list(F)]!=F)+np.count_nonzero(q[15:]<15)
            dk=np.count_nonzero(jk!=q[list(K)],axis=1)
            dl=np.count_nonzero(zl!=q[list(L)],axis=1)
            ii,jj=np.where(dk[:,None]+dl+base<=8)
            screen['hamming_pass']+=len(ii)
            qt=tuple(q.tolist())
            for i,j in zip(ii,jj):
                w=prod(Ginv[i][j],qt)
                m,b=project(w)
                assert length(w)==m+length(b)
                mins[m]+=1
                if m<=4:
                    balls.add((m,b))
                    example.setdefault(m,(P.index(p1),P.index(p2),qt,int(i),int(j),b))
print("nonidentity-phase screening",dict(screen),"projected length histogram",sorted(mins.items()))
print("distinct potentially forbidden balls by base cost",sorted(Counter(m for m,b in balls).items()))
print("first exceptional certificates",sorted(example.items()))
forbid=set()
for m,b in balls:
    forbid.update(r for r in ball(b,4-m) if length(r)%2==0)
print("forbidden even relative V permutations by length",sorted(Counter(map(length,forbid)).items()))

# A first thickening: even semilinear fractional maps on P^1(F9),
# with F9=F3[w]/(w^2+1), infinity indexed 9.
def plus(x,y): return (x%3+y%3)%3+3*((x//3+y//3)%3)
def times(x,y): return (x%3*(y%3)-x//3*(y//3))%3+3*((x%3*(y//3)+x//3*(y%3))%3)
rec={x:next(y for y in range(1,9) if times(x,y)==1) for x in range(1,9)}
frob=tuple(times(times(x,x),x) for x in range(9))+(9,)
M=set()
for a in range(9):
    for b in range(9):
        for c in range(9):
            for d in range(9):
                if times(a,d)==times(b,c) or next(x for x in (a,b,c,d) if x)!=1: continue
                v=[]
                for x in range(10):
                    n,e=(a,c) if x==9 else (plus(times(a,x),b),plus(times(c,x),d))
                    v.append(times(n,rec[e]) if e else 9)
                p=tuple(v)
                for q in (p,prod(frob,p)):
                    if length(q)%2==0: M.add(q)
print("M order",len(M),"lengths",sorted(Counter(map(length,M)).items()),
      "different-phase exclusions in M",len(M&forbid))
id10=tuple(range(10))
assert id10 not in forbid
bad=(M&forbid)|{p for p in M if length(p)==2}
if bad:
    R=[]
    blocked=set()
    for r in sorted(M):
        if r in blocked: continue
        R.append(r)
        blocked.update(prod(r,b) for b in bad)
else: R=sorted(M)
Rset=set(R)
assert all(prod(inv(r),s) not in bad for r in R for s in R if r!=s)
# Same phase: different D costs >=6 already; with D equal,
# different R costs >=4, plus >=2 for different g. With g equal
# the common phase specifies the same edge t, so distance is
# exactly the nonzero R length rather than two less.
assert min(length(prod(g,d)) for row in Ginv for g in row for d in D if d!=I)>=6
print("compatible M translates",len(R),"required full odd cosets certified",151200*len(R),
      "centers",42638400*len(R),"products",12791520000*len(R))
```
