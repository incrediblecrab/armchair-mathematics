```python
from itertools import combinations
from functools import cache, cmp_to_key
from bisect import bisect_left, bisect_right
from time import monotonic
from pysat.solvers import Solver

def run(t, seconds):
    start = monotonic()
    q = 2*t+1
    core = (0,1,3,4,6)
    w = [a for a in range(8) for _ in range(t if a in core else 1)]
    n = len(w)
    J = [[i for i in range(n) if w[i]==a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    def bit(M,a): return (M>>a)&1
    def common(M):
        return sum(1<<b for b in range(8) if all(blue(a,b) for a in range(8) if bit(M,a)))
    rect = [(U,common(U)) for U in range(1,256) if common(U) and common(common(U))==U]
    size = [sum(len(J[a]) for a in range(8) if bit(M,a)) for M in range(256)]
    Cs = [U for U,V in rect if U==V and size[U]==q]
    single = {1<<a for a in range(8)}
    fav = sorted(single|set(Cs)|{C & sum(1<<a for a in core) for C in Cs},
                 key=lambda A:(A.bit_count(),size[A]),reverse=True)
    split = {M:next((A for A in fav if A!=M and A&M==A),0) for M in range(1,256)}
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    with Solver(name='cadical195') as S:
        put = S.add_clause
        put([1])
        def add(*c):
            if 1 not in c: put([x for x in c if x!=-1])
        lt = [[-1]*n for _ in w]
        for x,y in combinations(range(n),2):
            u = 1 if w[x]==w[y] else var()
            lt[x][y],lt[y][x] = u,-u
        for a,b in combinations(range(8),2):
            for x in J[a]:
                for y,z in zip(J[b],J[b][1:]): add(-lt[x][y],lt[x][z])
            for y in J[b]:
                for x,z in zip(J[a],J[a][1:]): add(-lt[z][y],lt[x][y])
        for a,b,c in combinations(range(8),3):
            for x in J[a]:
                for y in J[b]:
                    for z in J[c]:
                        put([-lt[x][y],-lt[y][z],lt[x][z]])
                        put([lt[x][y],lt[y][z],-lt[x][z]])
        add(lt[J[5][0]][J[7][0]])
        @cache
        def ge(M,x,k):
            if bit(M,w[x]): return ge(M^(1<<w[x]),x,k-(x-J[w[x]][0]))
            if k<=0: return 1
            if k>size[M]: return -1
            if M in single: return lt[J[M.bit_length()-1][k-1]][x]
            A=split[M]
            B=M^A
            u=var()
            for i in range(max(0,k-size[B]),min(k,size[A])+1):
                add(-ge(A,x,i),-ge(B,x,k-i),u)
            for i in range(max(0,k-1-size[B]),min(k-1,size[A])+1):
                add(ge(A,x,i+1),ge(B,x,k-i),-u)
            return u
        for a,b,c,d in ((0,1,2,7),(3,4,2,5)):
            M=(1<<a)|(1<<b)
            x,y=J[c][0],J[d][0]
            for k in range(2*t+1):
                add(ge(M,x,k+1),ge(M,y,2*t-k))
                add(-ge(M,x,k),-ge(M,y,2*t+2-k))
        seq=[i//2 if i%2==0 else q-i//2 for i in range(q+1)]
        adj=[[] for _ in seq]
        for i,j in zip(seq,seq[1:]):
            adj[i].append(j)
            adj[j].append(i)
        for M in Cs:
            C=[a for a in range(8) if bit(M,a)]
            at={a:[var() for _ in range(q)] for a in C}
            for p in range(q):
                put([at[a][p] for a in C])
                for a,b in combinations(C,2): put([-at[a][p],-at[b][p]])
                for a in C:
                    for x in J[a]:
                        add(-ge(M,x,p),ge(M,x,p+1),at[a][p])
            for p in range(q+1):
                for a in range(8):
                    if a in C or all(not blue(a,c) for c in C): continue
                    red=[at[c][j-int(j>p)] for j in adj[p] for c in C if not blue(a,c)]
                    for x in J[a]: add(-ge(M,x,p),ge(M,x,p+1),*red)

        # A flag means some occurrence of type a passes BOTH rank tests:
        # at least l vertices from U precede it, but at most r from V.
        # Only the forward implications are needed. A single flag conflict
        # can exclude pivots at every pair of occurrences, not only x,y.
        @cache
        def exists(a,U,l,V,r):
            u=var()
            for x in J[a]:
                add(-ge(U,x,l),ge(V,x,r+1),u)
            return u
        masks=sorted({M for uv in rect for M in uv})
        templates=[]
        for U,V in rect:
            for a in range(8):
                for b in range(8):
                    if not blue(a,b): continue
                    for side in (0,1):
                        if not (bit(V,b) if side else bit(U,a)): continue
                        Ds=[D for D in Cs if bit(D,a if side else b)]
                        if Ds: templates.append((U,V,a,b,side,Ds))
        learned=set()
        models=plain=0
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"type-pair blocks",len(learned),
                      "rank flags",exists.cache_info().currsize,"individual paths",plain,
                      "conflicts",S.accum_stats()['conflicts'],"s",round(monotonic()-start,1),flush=True)
                return False
            models+=1
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda x,y: 0 if x==y else
                         -1 if lt[x][y] in model else 1))
            ranks={}
            for M in masks:
                f=[0]*n
                k=0
                for x in order:
                    f[x]=k
                    k+=bit(M,w[x])
                for a in range(8): ranks[M,a]=[f[x] for x in J[a]]
            proposals={}
            for U,V,a,b,side,Ds in templates:
                L,R=ranks[U,a],ranks[V,b]
                top=min(t,L[-1]+1-side,size[V]-R[0]-bit(V,b)+1)
                for h in range(1,top+1):
                    l=h-1+side
                    r=size[V]-bit(V,b)-h+1
                    i=bisect_left(L,l)
                    j=bisect_right(R,r)-1
                    need=q+1-2*h-side
                    for D in Ds:
                        A,B=ranks[D,a],ranks[D,b]
                        delta=need+bit(D,a)
                        low,high=A[i],B[j]-delta
                        if high<low: continue
                        mid=(low+high)//2
                        for z in {low,mid,high}:
                            left=(a,U,l,D,z)
                            right=(b,D,z+delta,V,r)
                            key=tuple(sorted((left,right)))
                            cover=(bisect_right(A,z)-i)*(j-bisect_left(B,z+delta)+1)
                            proposals[key]=max(proposals.get(key,0),cover)
            if proposals:
                # Take a spread of the cuts; any one forbids the model.
                keys=sorted(proposals,key=lambda k:(-proposals[k],k))
                for key in dict.fromkeys(keys[:70]+keys[70::max(1,(len(keys)-70)//65)]):
                    assert key not in learned
                    learned.add(key)
                    add(-exists(*key[0]),-exists(*key[1]))
                continue
            a=[w[x] for x in order]
            L=[[()]*n for _ in w]
            R=[[()]*n for _ in w]
            for i in reversed(range(n)):
                L[i][i]=R[i][i]=(i,)
                for j in range(i+1,n):
                    l,r=L[i][j-1],R[i+1][j]
                    if blue(a[i],a[j]):
                        if len(l)<1+len(R[i+1][j]): l=(i,)+R[i+1][j]
                        if len(r)<1+len(L[i][j-1]): r=(j,)+L[i][j-1]
                    L[i][j],R[i][j]=l,r
            p=max((row[-1] for row in L),key=len)
            if len(p)<=q:
                @cache
                def score(i,j,d):
                    if not d:
                        return max([1]+[1+score(i+1,k,1) for k in range(i+1,j+1)
                                        if blue(a[i],a[k])])
                    return max([1]+[1+score(k,j-1,0) for k in range(i,j)
                                    if blue(a[k],a[j])])
                exact=max(score(i,n-1,0) for i in range(n))
                red=sum(not any(blue(a[i],a[j]) for i,j in combinations(T,2))
                        for T in combinations(range(n),3))
                assert exact==len(p)==q and red==0
                print("SURVIVOR",t,''.join(map(str,a)),exact,red,flush=True)
                return True
            for z in range(0,len(p)-q,2):
                v=[order[i] for i in sorted(p[z:z+q+1])]
                add(*(-lt[x][y] for x,y in zip(v,v[1:])))
                plain+=1
        print("OPEN",t,"models",models,"type-pair blocks",len(learned),"individual paths",plain,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,b in ((10,18),(17,245)):
    if run(t,b): break
```
