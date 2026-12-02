```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

# Fuse translation with freezing. The mixed matrix has frozen columns
# f_p(u), 0<=u<=L, followed by active columns f_(p-q)(L).
# It is a path matrix: from (u,0) or (L,q), move left to time 0,
# increasing height by any nonnegative amount at each unit of time.
# Use vertical edges followed by one left edge per time slice.
# The sources are in boundary order, so all these minors are nonnegative.
@cache
def f(p,u):
    if p < 0: return 0
    if u == 0: return int(p == 0)
    return comb(u+p-1,p)

def det(rows):
    a=[list(row) for row in rows]
    if not a: return 1
    prev=sign=1
    for i in range(len(a)-1):
        k=next((k for k in range(i,len(a)) if a[k][i]),None)
        if k is None: return 0
        if k!=i:
            a[i],a[k]=a[k],a[i]
            sign=-sign
        v=a[i][i]
        for k in range(i+1,len(a)):
            w=a[k][i]
            for j in range(i+1,len(a)):
                a[k][j]=(v*a[k][j]-w*a[i][j])//prev
        prev=v
    return sign*a[-1][-1]

@cache
def mixed(P,L,us):
    k=len(P)-len(us)
    top=P[-1] if P else -1
    out=[]
    for Q in combinations(range(top+1),k):
        d=det([[f(p,u) for u in us]+[f(p-q,L) for q in Q] for p in P])
        assert d>=0,(P,L,us,Q,d)
        if d: out.append((Q,d))
    return out

def singleton_prefix(J,H):
    r=len(J)
    state={tuple(range(r)):prod(factorial(i) for i in range(r))}
    columns=J
    old=0
    for h in sorted(set(H)):
        n=sum(j<=h for j in columns)
        us=tuple(j-old for j in columns[:n])
        nxt=defaultdict(int)
        for P,c in state.items():
            for Q,v in mixed(P,h-old,us):
                nxt[Q]+=c*v
        columns=columns[n:]
        if h!=H[-1]:
            assert H.count(h)==1
            state={Q:c*(sum(Q)+sum(j-h for j in columns)) for Q,c in nxt.items()}
            old=h
        else:
            m=H.count(h)
            ans=0
            for Q,c in nxt.items():
                for A in combinations(range(len(Q)),m):
                    R=tuple(q+(i in A) for i,q in enumerate(Q))
                    if len(set(R))!=len(R): continue
                    v=det([[f(p,j-h) for j in columns] for p in R])
                    assert v>=0
                    ans+=c*prod(Q[i]+1 for i in A)*v
            return ans

def direct_group(J,H):
    r=len(J)
    paths={(0,)*r:1}
    for h in sorted(set(H),reverse=True):
        dst=defaultdict(int)
        for A in combinations([i for i,j in enumerate(J) if j>h],H.count(h)):
            for k,c in paths.items():
                for bits in range(1<<len(A)):
                    n=list(k); v=c
                    for a,i in enumerate(A):
                        if (bits>>a)&1:
                            v*=J[i]-h+k[i]; n[i]+=1
                        else: v*=-k[i]
                    if v: dst[tuple(n)]+=v
        paths=dst
    return sum(c*prod(J[l]+k[l]-J[i]-k[i] for l in range(r) for i in range(l))
               for k,c in paths.items())

checked=Counter()
for r in range(2,9):
    cases={tuple(range(2,r+2)),tuple(1+2*i for i in range(r)),
           tuple(i+max(0,i-r+5) for i in range(r))}
    for J in cases:
        hs=sorted({h for h in (1,2,3,4,J[r//2]-1,J[-1]-2,J[-1]-1)
                   if 0<h<J[-1]})
        for H in combinations_with_replacement(hs,4):
            if any(H.count(h)!=1 for h in H if h!=H[-1]): continue
            if H.count(H[-1])>sum(j>H[-1] for j in J): continue
            x=singleton_prefix(J,H)
            assert x==direct_group(J,H)>=0,(J,H,x)
            checked[r,H.count(H[-1])]+=1
    print("rank",r,"four-mark groups certified and matched by largest multiplicity",
          [checked[r,m] for m in range(1,5)],flush=True)

# For repeated smaller marks, try extending the mixed-transfer certificate
# across TWO thresholds h<g at once. Let t,z mark h,g. With L=g-h,
# R[p,p+1]=p+1 and T[p,q]=f_(p-q)(L), the active block is exactly
# (I+tR)T(I+zR) - tz T R. Frozen columns have no z dependence.
# Test whether individual exterior coordinates at t^m z^(4-m) suffice.
def two_level_coordinate(P,L,us,Q,m):
    n=4-m
    columns=[[(f(p,u),(p+1)*f(p+1,u),0,0) for p in P] for u in us]
    for q in Q:
        columns.append([(f(p-q,L),(p+1)*f(p+1-q,L),q*f(p-q+1,L),
                         q*((p+1)*f(p+2-q,L)-f(p+1-q,L))) for p in P])
    r=len(P)
    # Choose the marked rows of no matrix: instead assign t,z to columns,
    # allowing both marks on a column, then take an ordinary integer minor.
    ans=0
    for A in combinations(range(r),m):
        for B in combinations(range(len(us),r),n):
            types=[int(i in A)+2*int(i in B) for i in range(r)]
            ans+=det([[col[i][typ] for col,typ in zip(columns,types)] for i in range(r)])
    return ans

counts=Counter()
first={}
for r in range(2,6):
    for P in {tuple(range(r)),tuple(range(1,r+1)),tuple(i+(i>=r//2) for i in range(r))}:
        for L in (1,2,3,6):
            for us in ((),(1,),tuple(range(1,min(3,L,r)+1))):
                for Q in combinations(range(P[-1]+3),r-len(us)):
                    for m in (2,3):
                        if 4-m>len(Q): continue
                        c=two_level_coordinate(P,L,us,Q,m)
                        counts[m,(c>0)-(c<0)]+=1
                        if c<0 and m not in first:
                            first[m]=(P,L,us,Q,c)
    print("two-level test through rank",r,"first negative auxiliary coordinates",first,flush=True)
print("two-level coordinate signs (+,0,-)",{m:[counts[m,s] for s in (1,0,-1)] for m in (2,3)})

# Recombine every coordinate for actual columns in any obstructed block.
# If P is sparse this is an auxiliary alternant, not a Hankel minor;
# also compute the whole quartic Hankel layer independently from (8.1).
def layer81(J):
    r=len(J); N=r-1+max(J); S=sum(J)+comb(r,2)
    X=1<<(2+(factorial(r)*(N+1)**S).bit_length())
    ps=[[1,0,0,0,0]]
    for n in range(1,N+1):
        p=[X,0,0,0,0]
        for h in range(1,n):
            p=[(X+h)*p[d]+((n-h)*p[d-1] if d else 0) for d in range(5)]
        ps.append(p)
    dp={0:[1,0,0,0,0]}
    for i in range(r):
        nxt={}
        for mask,p in dp.items():
            for l,j in enumerate(J):
                if mask>>l&1: continue
                q=ps[i+j]; sg=1-2*((mask>>(l+1)).bit_count()%2)
                v=nxt.setdefault(mask|(1<<l),[0]*5)
                for d in range(5):
                    v[d]+=sg*sum(p[e]*q[d-e] for e in range(d+1))
        dp=nxt
    v=dp[(1<<r)-1][4]; out=[]
    for t in range(S+1):
        c=(v+X//2)%X-X//2
        if c: out.append((t,S-t-4,4,c))
        v=(v-c)//X
    assert not v
    return out

for m,(P,L,us,Q,c) in first.items():
    h=1; g=h+L
    active=tuple(range(1,len(Q)+1))
    J=tuple(h+u for u in us)+tuple(g+v for v in active)
    H=(h,)*m+(g,)*(4-m)
    recombined=sum(two_level_coordinate(P,L,us,B,m)*det([[f(p,u) for u in active] for p in B])
                   for B in combinations(range(P[-1]+3),len(Q)))
    if P==tuple(range(len(P))):
        assert recombined*prod(factorial(i) for i in P)==direct_group(J,H)
    print("auxiliary obstruction",P,L,us,Q,c,"J,H",J,H,"recombined",recombined,
          "actual group",direct_group(J,H),"direct (8.1) (x,a,b,c)",layer81(J),flush=True)
```
