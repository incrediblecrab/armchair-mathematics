```python
from itertools import permutations, combinations, combinations_with_replacement, islice
from collections import Counter, defaultdict
from functools import lru_cache
import random, time

seeds="-.1.11111 -.11.1111 -.111.111 1.1.1111 1.11.111 11.11.11 11.11.22211 11.111.22111 11.1111.21111 11.211.2211 11.2111.2111 111.111.21111 111.111.2211 111.211.2111 111.2211.32211 211.211.211 2211.2211.222 2211.2211.3111"
def arm(x): return tuple(map(int,x.replace("-","").ljust(6,"0")))
def dual(x): return tuple(x[0]-v for v in x[::-1])
A=sorted({p for b in seeds.split() for s in [tuple(map(arm,b.split(".")))]
          for t in (s,tuple(map(dual,s))) for p in permutations(t)})
idx={s:i for i,s in enumerate(A)}
G=[[idx[tuple(dual(s[j]) if d else s[j] for j in g)] for s in A]
   for d in (0,1) for g in permutations(range(3))]
def supports(k):
    return [s for s in combinations(range(len(A)),k)
            if all(s<=tuple(sorted(g[j] for j in s)) for g in G[1:])]
def boundary(s,m):
    x=[tuple(sum(a*b for a,b in zip(col,m)) for col in zip(*(A[i][j] for i in s))) for j in range(3)]
    t,rem=divmod(sum(map(sum,x)),6); assert not rem
    return x[0],x[1],tuple(t-a for a in x[2][::-1])
def tabs(p,q,r):
    n=len(p); used=[0]*n; rows=[]
    def visit(i):
        if i==n:
            if tuple(used)==q: yield tuple(rows)
            return
        prev=rows[-1] if rows else (0,)*n; w=r[i]-p[i]
        caps=[min(w,q[j]-used[j],used[j-1]-used[j] if j else w) for j in range(i+1)]
        tail=[0]*(i+2)
        for j in range(i,-1,-1): tail[j]=tail[j+1]+caps[j]
        row=[0]*n
        def put(j,left,b):
            if j==i+1:
                if left: return
                rows.append(tuple(row))
                for k,v in enumerate(row): used[k]+=v
                yield from visit(i+1)
                for k,v in enumerate(row): used[k]-=v
                rows.pop()
            else:
                for z in range(max(0,left-tail[j+1]),min(left,caps[j],b)+1):
                    row[j]=z
                    yield from put(j+1,left-z,b-z+prev[j])
        yield from put(0,w,p[i-1]-p[i] if i else w)
    if sum(p)+sum(q)==sum(r) and all(a<=b for a,b in zip(p,r)):
        yield from visit(0)

# Proper Horn equalities for D are useful cuts: repeating an index set I
# twice sends its Schubert partition to 2 R_2 lambda(I). Its Horn LR
# coefficient stays one by conjugation and Fulton, so factorization applies
# to R_2 D as well. Keep the strict supports separate from those cuts.
def horn():
    H=[]
    for k in range(1,6):
        J=list(combinations(range(6),k))
        shape={I:tuple((v-j) for j,v in reversed(list(enumerate(I)))) for I in J}
        for I in J:
            for K in J:
                for L in J:
                    if sum(shape[I])+sum(shape[K])==sum(shape[L]):
                        if len(list(islice(tabs(shape[I],shape[K],shape[L]),2)))==1:
                            H.append((I,K,L))
    return H
H=horn()
def hornmask(i):
    p,q,r=boundary((i,),(1,))
    return sum(1<<j for j,(I,K,L) in enumerate(H)
               if sum(p[a] for a in I)+sum(q[a] for a in K)==sum(r[a] for a in L))
masks=[hornmask(i) for i in range(len(A))]
def common(s):
    v=masks[s[0]]
    for i in s[1:]: v &= masks[i]
    return v
print("atoms, proper Horn inequalities",len(A),len(H),flush=True)

# Exact integer feasibility at the all-positive lower corner. Directly
# certify its upward-orthant exclusion if at least four unit hives exist.
for k in (2,3):
    allS=supports(k); hist=Counter(); strict=[]
    for s in allS:
        c=len(list(islice(tabs(*boundary(s,(1,)*k)),4)))
        h=bool(common(s))
        hist[h,c]+=1
        if not h and c<=3: strict.append((s,c))
    print("support size",k,"(proper equality, unit count capped at four):",sorted(hist.items()),flush=True)
    stats=Counter(); first={}
    for s,c0 in strict:
        for j in range(k):
            m=tuple(2 if x==j else 1 for x in range(k))
            p,q,r=boundary(s,m); c=len(list(islice(tabs(p,q,r),4)))
            if c==3:
                def conj(v): return tuple(2*sum(z>=a for z in v) for a in range(1,v[0]+1))
                u,v,w=map(conj,(p,q,r)); n=max(map(len,(u,v,w)))
                double=len(list(islice(tabs(*(a+(0,)*(n-len(a)) for a in (u,v,w))),7)))
                if double>=7:
                    print("CANDIDATE",s,m,(p,q,r),(u,v,w),flush=True)
                    raise SystemExit
            else: double=None
            stats[c0,c,double]+=1
            first.setdefault((c0,c,double),(s,m))
    print("strict, first increment (base count, new count capped at four, double if three):",sorted(stats.items()),flush=True)
    print("first examples:",first,flush=True)
```
