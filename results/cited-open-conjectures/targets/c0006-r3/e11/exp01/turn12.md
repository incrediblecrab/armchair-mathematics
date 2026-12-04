```python
from itertools import combinations
from functools import cache, cmp_to_key
from time import monotonic
from pysat.solvers import Solver

def run(t, seconds):
    start = monotonic()
    q = 2*t+1
    core = {0,1,3,4,6}
    w = [a for a in range(8) for _ in range(t if a in core else 1)]
    n = len(w)
    J = [[i for i in range(n) if w[i]==a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    def has(M,a): return (M>>a)&1
    def common(M):
        return sum(1<<b for b in range(8) if all(blue(a,b) for a in range(8) if has(M,a)))
    rect = [(M,common(M)) for M in range(1,256) if common(M) and common(common(M))==M]
    size = [sum(len(J[a]) for a in range(8) if has(M,a)) for M in range(256)]
    Cs = [M for M,V in rect if M==V and size[M]==q]
    single = {1<<a for a in range(8)}
    fav = sorted(set(Cs)|{M & sum(1<<a for a in core) for M in Cs}|single,
                 key=lambda A:(A.bit_count(),size[A]),reverse=True)
    split = {M:next((A for A in fav if A!=M and A&M==A),0) for M in range(1,256)}
    nv = 1
    def var():
        nonlocal nv
        nv+=1
        return nv
    with Solver(name='cadical195') as S:
        put=S.add_clause
        put([1])
        def add(*c):
            if 1 not in c: put([x for x in c if x!=-1])
        lt=[[-1]*n for _ in w]
        for x,y in combinations(range(n),2):
            u=1 if w[x]==w[y] else var()
            lt[x][y],lt[y][x]=u,-u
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
            if has(M,w[x]):
                return ge(M^(1<<w[x]),x,k-(x-J[w[x]][0]))
            if k<=0: return 1
            if k>size[M]: return -1
            if M in single: return lt[J[M.bit_length()-1][k-1]][x]
            A=split[M]
            B=M^A
            la,lb=size[A],size[B]
            u=var()
            for i in range(max(0,k-lb),min(la,k)+1):
                add(-ge(A,x,i),-ge(B,x,k-i),u)
            for i in range(max(0,k-1-lb),min(la,k-1)+1):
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
            C=[a for a in range(8) if has(M,a)]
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

        # A plain biclique at any cut gives a left-start AP on 2t+2
        # vertices iff both sides supply at least t+1 vertices.
        for U,V in rect:
            if min(size[U],size[V])<=t: continue
            for x,a in enumerate(w):
                if has(U,a):
                    add(-ge(U,x,t),ge(V,x,size[V]-t-has(V,a)))
                if has(V,a):
                    add(-ge(U,x,t+1),ge(V,x,size[V]-t))

        masks={M for uv in rect for M in uv}
        pool={(a,b,d):[(U,V) for U,V in rect if (has(V,b) if d else has(U,a))]
              for a in range(8) for b in range(8) for d in (0,1)}
        tails={a:[M for M in Cs if has(M,a)] for a in range(8)}
        learned=set()
        counts=[0,0,0]
        def cut(c,k):
            key=tuple(sorted({v for v in c if v!=-1}))
            assert 1 not in key
            if key not in learned:
                put(list(key))
                learned.add(key)
                counts[k]+=1
        models=0
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"clique/biclique/full blocks",counts,
                      "conflicts",S.accum_stats()['conflicts'],"s",round(monotonic()-start,1),flush=True)
                return False
            models+=1
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda x,y:0 if x==y else -1 if lt[x][y] in model else 1))
            ranks={}
            for M in masks:
                f=[0]*n
                k=0
                for x in order:
                    f[x]=k
                    k+=has(M,w[x])
                ranks[M]=f
            before=len(learned)
            for x,y in combinations(order,2):
                a,b=w[x],w[y]
                if not blue(a,b): continue
                for side in (0,1):
                    last=a if side else b
                    opts=[]
                    for U,V in pool[a,b,side]:
                        h=min(ranks[U][x]+1-side,size[V]-ranks[V][y]-has(V,b)+1)
                        if h>0: opts.append((h,U,V))
                    opts.sort(reverse=True)
                    for D in tails[last]:
                        f=ranks[D]
                        X=has(D,a)
                        inside=f[y]-f[x]-X
                        m=max(1,(q+2-side-inside)//2)
                        for top,U,V in opts:
                            if top<m: break
                            for h in {m,top}:
                                g=[-ge(U,x,h-1+side),ge(V,y,size[V]-has(V,b)-h+2)]
                                need=q+1-2*h-side
                                if need<=0:
                                    cut(g+[-lt[x][y]],int(U!=V))
                                else:
                                    # These two rank bounds imply x<y, so
                                    # the relative-order guard is redundant.
                                    for r in {f[x],f[y]-need-X}:
                                        cut(g+[ge(D,x,r+1),-ge(D,y,r+need+X)],int(U!=V))
            if len(learned)>before: continue
            word=[w[x] for x in order]
            @cache
            def path(i,j,left):
                if left:
                    return max([(i,)]+[(i,)+path(i+1,k,False) for k in range(i+1,j+1)
                                       if blue(word[i],word[k])],key=len)
                return max([(j,)]+[(j,)+path(k,j-1,True) for k in range(i,j)
                                   if blue(word[k],word[j])],key=len)
            p=max((path(i,n-1,True) for i in range(n)),key=len)
            path.cache_clear()
            if len(p)<=q:
                R=[1]*n
                best=1
                for i in reversed(range(n-1)):
                    l=1
                    for j in range(i+1,n):
                        old=l
                        if blue(word[i],word[j]):
                            l=max(l,R[j]+1)
                            R[j]=max(R[j],old+1)
                    best=max(best,l)
                red=sum(not any(blue(word[i],word[j]) for i,j in combinations(T,2))
                        for T in combinations(range(n),3))
                assert best==len(p)==q and red==0
                print("SURVIVOR",t,''.join(map(str,word)),"maximum",best,"red triangles",red,flush=True)
                return True
            for s in range(0,len(p)-q,2):
                v=[order[i] for i in sorted(p[s:s+q+1])]
                cut([-lt[i][j] for i,j in zip(v,v[1:])],2)
        print("OPEN",t,"models",models,"clique/biclique/full blocks",counts,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,b in ((17,115),(18,145)):
    if run(t,b): break
```
