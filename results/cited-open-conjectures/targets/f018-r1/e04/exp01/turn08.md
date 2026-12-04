```python
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from operator import or_, and_, xor
from collections import Counter
import sympy as sp

@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b

def classify(T):
    n=len(T);N=n+3;U=tris(0,N-1);B=sp.zeros(n);nodes=[]
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in T or x in bd for x in F): continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    I=B.inv();V=[tuple(map(int,I[:,j])) for j in range(n)]
    P=[]
    for m in range(1,1<<n):
        deg=[sum(m>>i&1 for i in nd) for nd in nodes]
        if max(deg)<=2 and deg.count(1)==2:P.append(m)
    branches=[(i,tuple((1<<a)|(1<<b) for a,b in combinations(nd,2)))
              for i,nd in enumerate(nodes) if len(nd)==3]
    X=sorted(set(x for A in U for x in A)-set(T));ix={x:i for i,x in enumerate(X)}
    path=[sum(1<<i for i,y in enumerate(T) if cross(x,y)) for x in X]
    seg=[sum(1<<m for m in P if m&p==m) for p in path]
    supports={0}
    for A in U:
        a=[ix[x] for x in A if x in ix]
        supports.update(sum(1<<i for i in f) for k in range(1,len(a)+1) for f in combinations(a,k))
    supports=sorted(supports,key=lambda s:(s.bit_count(),s))
    H={0:0}
    for s in supports[1:]:
        bit=s&-s;H[s]=H[s^bit]|seg[bit.bit_length()-1]
    full=(1<<n)-1
    @cache
    def transform(h,root):
        F=[]
        for i,nd in enumerate(nodes):
            if i==root:continue
            pairs=[(a,b) for a,b in combinations(nd,2) if h>>((1<<a)|(1<<b))&1]
            for t in range(1<<len(nd)):
                sg={e:(-1 if t>>k&1 else 1) for k,e in enumerate(nd)}
                if all(sg[a]!=sg[b] for a,b in pairs):break
            else:raise AssertionError
            F.append(tuple(sg.get(e,0) for e in range(n)))
        ep=[]
        for m in P:
            if not h>>m&1:continue
            f=tuple(sum(r[e] for e in range(n) if m>>e&1) for r in F)
            col=tuple((i,z) for i,z in enumerate(f) if z)
            assert len(col) in (1,2) and all(abs(z)==1 for i,z in col)
            ep.append(col)
        W=[tuple(sum(a*b for a,b in zip(r,v)) for r in F) for v in V]
        return ep,W
    @cache
    def cut(h):
        roots=[i for i,turns in branches if all(h>>m&1 for m in turns)]
        if not roots:return 0
        assert len(roots)==1
        ep,W=transform(h,roots[0]);ob=0
        for C in range(1,1<<n):
            js=[j for j,w in enumerate(W) if not ob>>j&1 and sum(w[i] for i in range(n) if C>>i&1)%2]
            if not js:continue
            adj=[[] for _ in range(n)];half=set()
            for col in ep:
                i,s=col[0]
                if len(col)==1:
                    if not C>>i&1:half.add(i)
                else:
                    k,t=col[1]
                    if (C>>i^C>>k)&1:continue
                    adj[i].append((k,-s*t));adj[k].append((i,-s*t))
            sg={}
            for i in range(n):
                if i in sg:continue
                sg[i]=1;cc=[i];unbalanced=False
                for u in cc:
                    for k,f in adj[u]:
                        if k not in sg:sg[k]=sg[u]*f;cc.append(k)
                        elif sg[k]!=sg[u]*f:unbalanced=True
                if not unbalanced and half.isdisjoint(cc):
                    js=[j for j in js if not sum(sg[k]*W[j][k] for k in cc)]
            ob|=sum(1<<j for j in js)
        return ob
    @cache
    def status(h):
        roots=[turns for _,turns in branches if all(h>>m&1 for m in turns)]
        if len(roots)<2:return cut(h),0
        possible=sum(1<<j for j,v in enumerate(V)
                     if all(not z or h>>(1<<i)&1 for i,z in enumerate(v)))
        ob=0
        for turns in roots:
            for t in turns:
                sub=sum(1<<m for m in P if h>>m&1 and m&t!=t)
                ob|=cut(sub)
        assert not ob&~possible
        missing=possible&~ob
        if not missing:return ob,0
        # A two-branch obstruction may use all three turns at both vertices.
        # Search only undecided directions, and stop once each has a witness.
        L=[m for m in P if h>>m&1]
        wt={m:sum(64**i for i in range(n) if m>>i&1) for m in L}
        vs=[sum(z*64**i for i,z in enumerate(v)) for v in V]
        @cache
        def sums(f):
            if not f:return frozenset([0])
            A=sums(f[:-1]);w=wt[f[-1]]
            return A|frozenset(a+w for a in A)
        def attainable(f,m):
            a=sums(f[:len(f)//2]);b=sums(f[len(f)//2:])
            if len(a)>len(b):a,b=b,a
            return any(m-x in b for x in a)
        for size in range(3,9):
            for prefix in combinations(L,size-1):
                last=reduce(xor,prefix)
                if last<=prefix[-1] or last not in wt:continue
                O=prefix+(last,)
                half=sum(wt[m] for m in O)//2
                if attainable(O,half):continue
                for k in range((8-size)//2+1):
                    for extra in combinations_with_replacement(L,k):
                        f=tuple(sorted(O+extra+extra))
                        md=half+sum(wt[m] for m in extra)
                        if k and attainable(f,md):continue
                        for j in range(n):
                            if missing>>j&1 and attainable(f,md+vs[j]):
                                ob|=1<<j;missing^=1<<j
                        if not missing:
                            sums.cache_clear()
                            return ob,0
        sums.cache_clear()
        return ob,missing
    result={s:status(H[s]) for s in supports}
    tally=Counter();minimal=Counter();liste=[]
    for s in supports:
        ob,unknown=result[s];k=s.bit_count()
        tally[k,'total']+=n;tally[k,'ob']+=ob.bit_count();tally[k,'unknown']+=unknown.bit_count()
        sub=reduce(or_,(result[s^(1<<i)][0] for i in range(len(X)) if s>>i&1),0)
        assert sub&~ob==0
        new=ob&~sub
        if new:
            minimal[k]+=new.bit_count()
            liste.append((tuple(X[i] for i in range(len(X)) if s>>i&1),
                          tuple(T[j] for j in range(n) if new>>j&1)))
    transform.cache_clear();cut.cache_clear();status.cache_clear()
    return tally,minimal,liste

for n in (4,6):
    N=n+3;total=Counter();mins=Counter()
    for T in sorted(t for t in tris(0,N-1) if t==canon(t,N)):
        cnt,mi,lst=classify(T);total.update(cnt);mins.update(mi)
        if lst:
            print("T",T,"minimal obstruction-support/directions by number of active arcs",
                  sorted(mi.items()),"unclassified",sum(cnt[k,"unknown"] for k in range(n+1)),flush=True)
            if n==4:
                for q in lst:print("  minimal support and directions:",q)
    print("A",n,"exact-support/direction counts by active non-initial diagonals",
          [(k,total[k,'total'],total[k,'ob'],total[k,'unknown']) for k in range(n+1)],
          "(total, admits nonsplit, undecided); inclusion-minimal obstructed counts",sorted(mins.items()),flush=True)
```
