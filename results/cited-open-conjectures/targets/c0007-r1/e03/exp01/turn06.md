```python
from itertools import combinations as C
from collections import Counter
from functools import lru_cache
from hashlib import sha256

# a=19: P=[18], H=[19,24], all of P red and all of H blue to 25.
# Enumerate the six *individual* cross-column sizes. For each h in H,
# its red neighbourhood is obtained from P by removing z_h vertices
# and appending the red neighbours of h in H. It too must satisfy the
# 18-vertex red-K4-free edge bounds; this couples the six columns.
def cap(n, passes=4):
    return sum(max(n-j,0) for j in range(1,passes+1))

def tur(n,k):  # min blue edges when there is no red K_(k+1)
    q,r=divmod(n,k)
    return (k-r)*q*(q-1)//2+r*q*(q+1)//2

L4=[tur(n,3) for n in range(19)]
L4[16:19]=[39,47,58]
L3=[n*(n-1)//2-min(n*n//4,5*n//2,(7*n-25)//2 if n>10 else 1000)
    for n in range(13)]

I=range(6)
edges=tuple(C(I,2))
idx={p:k for k,p in enumerate(edges)}
sub=range(1,64)
pc=int.bit_count
U=[tuple(i for i in I if m>>i&1) for m in range(64)]
eind=[sum(1<<idx[p] for p in C(u,2)) for u in U]

# Any subset of P that is blue to the same suffix vertex loses at most
# this many internal edges: except for its earliest vertex it avoids
# AP4, whose two-pass edge upper bound is 2s-3.
def column_inside(t):
    return min(cap(t),max(0,t-1)+cap(max(0,t-1),2))

@lru_cache(None)
def compositions(k,b):
    if not k:
        return ((),)
    return tuple((v,)+s for v in range(b+1) for s in compositions(k-1,b-v))

def blue_trip(A):
    return any(A[i]>>j&1 and A[i]>>k&1 and A[j]>>k&1 for i,j,k in C(I,3))

def run(mask):
    if not (mask>>idx[4,5]&1):
        return "safe edge",[],[]
    A=[0]*7
    for bit,(i,j) in enumerate(edges):
        if mask>>bit&1:
            A[i]|=1<<j
            A[j]|=1<<i
    for i in I:
        A[6]|=1<<i
        A[i]|=64
    def B(i,j):
        return A[i]>>j&1
    if any(B(x,f) and B(b,f) and B(b,e) and B(c,e) and B(c,d)
           for x,b,c,d,e,f in C(range(7),6)):
        return "suffix AP6",[],[]
    if any(not (mask&eind[m]) for m in sub if pc(m)==3):
        return "red triple versus 11 starts",[],[]
    if any((mask&eind[m])==eind[m] for m in sub if pc(m)==5):
        return "suffix K5 blue",[],[]
    D=tuple(63 & ~(A[i]|1<<i) for i in I)
    k=tuple(map(pc,D))
    h=pc(mask)
    budget=84-h-58
    forced=sum(1<<f for f in I if any(B(b,f) and B(b,e) and B(c,e) and B(c,d)
                                        for b,c,d,e in C(range(f),4)))
    residual=budget-sum(k)
    if residual<0 or any(k[i] and forced>>i&1 for i in I):
        return "degree/budget",[],[]
    redpairs=[(i,j) for i,j in edges if not B(i,j)]
    he=[pc(mask&eind[m]) for m in range(64)]
    # For every U, e(P+U) and e(P+U+25) give an upper bound on e(P).
    # Subtracting these from the lower bound on e(P+H+25) gives a
    # nonnegative-excess (peeling deficit) test even before filling P.
    raw=[]
    strong=[]
    for extra in compositions(6,residual):
        z=tuple(x+y for x,y in zip(k,extra))
        s=sum(z)
        if any(z[i] and forced>>i&1 for i in I): continue
        if any(z[i]+z[j]<6 for i,j in redpairs): continue
        if any(t>8 for t in z): continue  # 7 nondesignated + at most 1 of 11 starts
        lo=max(58,87-6-h-s)
        hi=min(62,90-6-h-s)
        su=[0]*64
        for m in sub:
            bit=m&-m
            su[m]=su[m^bit]+z[bit.bit_length()-1]
            t=pc(m)
            hi=min(hi,cap(18+t)-su[m]-he[m],
                   cap(19+t)-su[m]-he[m]-t)
        if lo>hi: continue
        raw.append(z)

        # H is red-triangle-free, so D_i is a blue clique. In R_i,
        # newly added edges number <= choose(k_i,2)+sum_{j in D_i}z_j.
        # Removing the z_i vertices from P deletes >=5 z_i - e(P[Y_i])
        # because each vertex in P has >=5 blue neighbours in P.
        for i in I:
            t=z[i]
            w=18-t+k[i]
            if w>18:
                lo=100;break
            lo=max(lo,L4[w]+5*t-column_inside(t)-su[D[i]]-he[D[i]])
        if lo>hi: continue

        # For a red pair i,j, all P vertices red to both induce a
        # triangle-free red graph. Test every union size, not merely
        # the column-sum inequality. Overlap o deletes o of j's blue
        # edges from R_i and o of i's from R_j.
        possible=True
        for i,j in redpairs:
            poss=[]
            for o in range(min(z[i],z[j])+1):
                t=z[i]+z[j]-o
                r=18-t
                if not 0<=r<=12: continue
                need=max(L3[r]+L4[t],
                         L3[r]+5*t-cap(t),
                         L4[18-z[i]+k[i]]+5*z[i]-column_inside(z[i])
                             -su[D[i]]+o-he[D[i]],
                         L4[18-z[j]+k[j]]+5*z[j]-column_inside(z[j])
                             -su[D[j]]+o-he[D[j]])
                if need<=hi:
                    poss.append((o,need))
            if not poss:
                possible=False;break
            lo=max(lo,min(need for _,need in poss))
        if not possible or lo>hi: continue
        strong.append((z,lo,hi))
    return "profiles",raw,strong

reasons=Counter()
stages=Counter()
kept={}
rawm=[]
for m in range(1<<15):
    why,raw,viable=run(m)
    reasons[why]+=1
    if raw: rawm.append(m)
    if viable: kept[m]=viable
    stages["single-cut degree profiles"]+=len(raw)
    stages["all red-neighbourhood profiles"]+=len(viable)
print("suffix filter",dict(reasons),flush=True)
print("ordered suffix masks: simple degree profiles",len(rawm),
      "after coupled cuts",len(kept),"profile counts",dict(stages),flush=True)
print("minimum allowable e(P) by suffix mask",
      dict(Counter(min(row[1] for row in rows) for rows in kept.values())),flush=True)
print("surviving masks digest",sha256(",".join(map(str,kept)).encode()).hexdigest(),
      "examples",list(kept)[:10],flush=True)

# Stronger test on all surviving degree profiles: colour the 18 prefix
# rows by their cross mask without committing to a vertex order.
# Enumerate only the 7 nondesignated rows (at least 11 start AP4 in
# P). Each column has <=1 incidence among the 11 designated rows.
# The seven rows can be permuted for this relaxation. Instead of
# guessing 7 full masks at once, split columns and canonically sort
# the partial rows after each new column. Keep only the first
# feasible assignment per endpoint mask, or exhaust all branches.
from time import monotonic
start=monotonic()
hist=Counter()
limited=0
tested=0
examples=[]
for m,rows in sorted(kept.items(),key=lambda x:len(x[1])):
    if monotonic()-start>105: break
    adj=[sum(1<<j for j in I if i!=j and
             (m>>idx[tuple(sorted((i,j)))]&1)) for i in I]
    D=[63&~(adj[i]|1<<i) for i in I]
    redpairs=[(i,j) for i,j in edges if not (adj[i]>>j&1)]
    # Subsets inducing at least one red edge: their common red rows
    # are triangle-free. Each outside row missing any red edge of
    # that subset has >= w-5 blue neighbours in those w common rows.
    R=[u for u in sub if any(u>>i&u>>j&1 for i,j in redpairs)]
    covers={u:tuple((v&u) for v in range(64)
                   if all(v&((1<<i)|(1<<j)) for i,j in redpairs
                          if (u>>i)&(u>>j)&1)) for u in R}
    covers={u:set(vs) for u,vs in covers.items()}
    node=[0]
    def profile(z,lo,hi):
        order=tuple(sorted(I,key=lambda i:(-z[i],i)))
        # Count indistinguishable rows of each partial type in two
        # groups. A deficit of future search time is always UNKNOWN.
        def rec(t,groups):
            node[0]+=1
            if node[0]%256==0 and monotonic()>deadline:
                raise TimeoutError
            if t==6:
                ns=[0]*64
                for _,v,n in groups:
                    ns[v]+=n
                for u in R:
                    w=sum(ns[v] for v in range(64) if not v&u)
                    if w>12: return False
                    missed=sum(ns[v] for v in range(64) if v&u and (v&u) not in covers[u])
                    if L3[w]+L4[18-w]+max(0,w-5)*missed>hi: return False
                # Exact losses from both sums of overlapping columns
                # and from red neighbours inside the suffix.
                for i in I:
                    t0=z[i]
                    cross=sum(n*pc(v&D[i]) for v,n in enumerate(ns)
                              if not (v>>i&1))
                    k=pc(D[i])
                    if L4[18-t0+k]+5*t0-column_inside(t0)-cross-k*(k-1)//2>hi:
                        return False
                return True
            i=order[t]
            bit=1<<i
            def distribute(j,left,used,out):
                if j==len(groups):
                    if left: return False
                    for a,b in redpairs:
                        if a in order[:t+1] and b in order[:t+1]:
                            if sum(n for _,v,n in out if not v&((1<<a)|(1<<b)))>12:
                                return False
                    return rec(t+1,tuple(out))
                g,v,n=groups[j]
                more=sum(min(nn,1-used) if gg else nn for gg,_,nn in groups[j+1:])
                for s in range(max(0,left-more),min(left,n,1-used if g else n)+1):
                    nxt=out+([(g,v,n-s)] if s<n else [])+([(g,v|bit,s)] if s else [])
                    if distribute(j+1,left-s,used+(s if g else 0),nxt):
                        return True
                return False
            return distribute(0,z[i],0,[])
        return rec(0,((0,0,7),(1,0,11)))
    deadline=min(start+105,monotonic()+0.28)
    try:
        witness=next((z for z,lo,hi in rows if profile(z,lo,hi)),None)
    except TimeoutError:
        limited+=1
        continue
    tested+=1
    hist["profile survives" if witness is not None else "exhausted"]+=1
    if len(examples)<12:
        examples.append((m,witness,node[0]))
print("aggregate-mask exhaustion",dict(hist),"unknown/time limit",limited,
      "unstarted",len(kept)-tested-limited,"examples",examples,flush=True)
```
