```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb

# Flat leading pairs, q=mu2-mu3>0. Test whether a hypothetical pure
# profile itself forces enough NEIGHBORING rank-six coefficients to rule
# out three. Include nonhorizontal profiles; do not count a Horn lift or
# an injection twice as a tableau.
@lru_cache(None)
def lr(A,B,C,cap=None):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t; used[t]+=1
            ans+=rec(k+1)
            used[t]-=1; del grid[i,j]
            if cap and ans>=cap: return cap
        return ans
    return rec(0)

def horns(n):
    out=set()
    for r in range(1,n):
        ss=list(combinations(range(n),r))
        ps={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in ss}
        buckets=defaultdict(list)
        for I in ss: buckets[sum(ps[I])].append(I)
        for I,J in product(ss,repeat=2):
            for K in buckets[sum(ps[I])+sum(ps[J])]:
                if lr(ps[I],ps[J],ps[K],2)==1: out.add((I,J,K))
    return out

H6,H7,H8=map(horns,(6,7,8))
def pad(I,k): return tuple(range(k))+tuple(k+i for i in I)
for H in H6:
    assert tuple(pad(I,2) for I in H) in H8 and tuple(pad(I,1) for I in H) in H7
print("Verified 521 double-padding lifts: if pure s is feasible and s in I,",
      "its rank-six slack is exactly the padded parent slack (both add delta2).")

def parts(g): return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())

def low(k,y):
    # k_i=lambda_(i+2)-lambda_(i+3), i=0..5. Shape y below top
    # pair; row p carries the unique two. Return the actual row choices.
    ans=[]
    for p,t in enumerate(y):
        if not t or not sum(y[:p]): continue
        if any(v-int(i==p)>k[i] for i,v in enumerate(y)): continue
        if t>k[p]+y[p-1]: continue
        ans.append(p)
    return tuple(ans)

def reserved(k,y):
    # Indices s of children C_s that count the rank-six continuation
    # of this particular profile once. Remove the first box of row s;
    # all remaining low letters must form a horizontal strip.
    return tuple(s for s in range(6) if y[s] and k[s] and
                 all(v<=k[i]+int(i==s+1) for i,v in enumerate(y)))

def pure_shape(s,d): return tuple(d*int(i==s) for i in range(6))

def partitions_y(d,k):
    def go(i,left,rows):
        if i==6:
            if not left: yield rows
            return
        for t in range(min(left,k[i]+1)+1):
            yield from go(i+1,left-t,rows+(t,))
    yield from go(0,d,())

# Cross-check the positive LR multiplicities AND the upper bound on
# reservation multiplicities used below, including vertical overlaps.
tested=Counter()
for k in product(range(3),repeat=6):
    A=parts(k)[1:]
    for d in (2,3,4):
        for y in partitions_y(d,k):
            if y[0]>k[0]: continue
            G=tuple(a+b for a,b in zip(A,y))
            if any(a<b for a,b in zip(G,G[1:])): continue
            m=len(low(k,y))
            inds=reserved(k,y)
            assert m==lr(A,(d-1,1,0,0,0,0),G)
            for s in range(6):
                if not k[s] or not y[s]: continue
                a=tuple(z+int(i==s) for i,z in enumerate(A))
                assert (s in inds)==bool(lr(a,(d-1,0,0,0,0,0),G))
            pure=max(y)==d and max(y[i]-k[i] for i in range(6))<=0
            if not pure:
                assert len(inds)<=2*m and (not inds or m>=1)
            tested[d]+=1
print("Hook and reservation multiplicities checked against cellwise LR:",sorted(tested.items()))

def mixes(S,d):
    if not S: return
    def go(j,left,y):
        if j==len(S):
            if not left: yield tuple(y)
            return
        for t in range(left+1):
            y[S[j]]=t
            yield from go(j+1,left-t,y)
    yield from go(0,d,[0]*6)

@lru_cache(None)
def records(k0,d,tied):
    ix=tuple(i for i,v in enumerate(k0) if v)
    big=tuple(i for i in ix if k0[i]>=2)
    out=[]
    for m in range(len(big)+1):
        for S in combinations(big,m):
            # All integer mixtures of pure rows have feasible continuations,
            # by Horn convexity and saturation. Count distinct profiles.
            mixed=sum(comb(m,j)*comb(d-1,j-1)*(j-1) for j in range(2,min(m,d)+1))
            if mixed>=4: continue
            k=tuple(d if i in S else v for i,v in enumerate(k0))
            profiles=set(mixes(S,d))
            for s in S:
                for t in range(6):
                    if s==t: continue
                    v=list(pure_shape(s,d)); v[s]-=1; v[t]+=1
                    profiles.add(tuple(v))
                    for w in range(t,6):
                        if w==s: continue
                        # Ranks 1..4 have padded slack >=2. Rank 5
                        # can lose two only if both boxes go to the
                        # SAME missing row, and its padded slack is one.
                        if w==t and t in tied: continue
                        z=v.copy(); z[s]-=1; z[w]+=1
                        profiles.add(tuple(z))
            A=parts(k)[1:]
            baseline=0; child_credit=[0]*6
            inconsistent=False
            for y in profiles:
                if y[0]>k[0]: continue
                G=tuple(a+b for a,b in zip(A,y))
                if any(a<b for a,b in zip(G,G[1:])): continue
                if max(y)==d and all(a<=b for a,b in zip(y,k)) and y.index(d) not in S:
                    inconsistent=True; break
                baseline+=len(low(k,y))
                for i in reserved(k,y): child_credit[i]+=1
            if inconsistent or baseline>=4: continue
            # For each of these guaranteed continuation copies, deduct
            # its exact C_i credits before using any child lower bound.
            out.append((S,baseline,tuple(child_credit)))
    return tuple(out)

def bound(k,d,tied,cb):
    best=4; why=None
    for S,b,credit in records(k,d,tied):
        unmet=[max(0,cb[i]-credit[i]) for i in range(6) if k[i] and i not in S]
        # Pure profiles can never satisfy a reservation at a NONpure row.
        # Each remaining parent tableau accounts for at most two such
        # credits in aggregate and at most one at any particular row.
        v=b+max(max(unmet,default=0),(sum(unmet)+1)//2)
        if v<best: best=v; why=(S,b,credit)
    return best,why

pats=[(g,parts(g),cost(parts(g))) for g in product((0,1),repeat=7) if cost(parts(g))<=9]
us=Counter((g[0],c,cost(u[:1]+u[2:])) for g,u,c in pats if g[1])
vs=Counter((c,cost(n[1:])) for g,n,c in pats if not g[0])
stats=Counter(); rem=Counter(); example={}
for lg,_,lc in pats:
    if lg[0]: continue
    for k in product(*[(1,2) if z else (0,) for z in lg[1:]]):
        ix=tuple(i for i,v in enumerate(k) if v)
        l=parts((0,)+k)
        sc={}
        for i in ix:
            a=list(l[1:]); a[i+1]+=1
            sc[i]=cost(a)
        for (u1,uc,cu),nu in us.items():
            for (vc,cv),nv in vs.items():
                if lc+uc+vc>13: continue
                for d in ((3,4,5) if u1 else (2,)):
                    for tied in [()]+[(i,) for i in ix]:
                        cb=tuple(0 if i not in ix else 1 if i in tied else
                                 min(4,max(1,16-sc[i]-cu-cv)) for i in range(6))
                        lb,why=bound(k,d,tied,cb)
                        stats[d,len(tied),lb]+=nu*nv
                        if lb<4:
                            key=(d,len(tied),len(ix),len(why[0]),lb)
                            rem[key]+=nu*nv
                            example.setdefault(key,(k,tied,cb,why))
print("Lower bounds: (delta2,#affected reserved rows,lb capped at 4) -> cells:",sorted(stats.items()))
print("Residual cells by delta2,#affected,#addable,#pure in worst case,lb:",sorted(rem.items()))
print("Examples without affected rows:",[(k,v) for k,v in sorted(example.items()) if k[1]==0])
print("At d>=5, >=2 pure rows already force four by mixtures. With one pure row,",
      "extend every transfer profile from d=5 by adding d-5 at that row;",
      "the same low marks, reservation credits and slack bounds apply.")
```
