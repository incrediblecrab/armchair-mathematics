```python
from itertools import combinations
from functools import cache, cmp_to_key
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
                    hits=[]
                    for x in J[a]:
                        lo,hi=ge(M,x,p),ge(M,x,p+1)
                        if lo==-1 or hi==1: continue
                        u=var()
                        hits.append(u)
                        add(-u,lo)
                        add(-u,-hi)
                        add(-lo,hi,u)
                        add(-u,at[a][p])
                    add(-at[a][p],*hits)
            for p in range(q+1):
                for a in range(8):
                    if a in C or all(not blue(a,c) for c in C): continue
                    red=[at[c][j-int(j>p)] for j in adj[p] for c in C if not blue(a,c)]
                    for x in J[a]: add(-ge(M,x,p),ge(M,x,p+1),*red)

        # H(x,y,s,h) is a shared lower-bound flag for an exterior
        # prefix of length 2h+s, conditional on x<y. Factor the
        # rectangle and interior-clique clauses through the same flag.
        opts={(a,b,s):[(U,V) for U,V in rect if (bit(V,b) if s else bit(U,a))]
              for a in range(8) for b in range(8) for s in (0,1)}
        masks={M for U,V in rect for M in (U,V)}
        flags={}
        extra=set()
        def flag(x,y,s,h):
            key=(x,y,s,h)
            if key not in flags:
                u=flags[key]=var()
                for U,V in opts[w[x],w[y],s]:
                    add(-ge(U,x,h-1+s),ge(V,y,size[V]-bit(V,w[y])-h+2),u)
                if 2*h+s>q: add(-lt[x][y],-u)
            return flags[key]
        def path(word):
            L=[[()] * n for _ in w]
            R=[[()] * n for _ in w]
            for i in reversed(range(n)):
                L[i][i]=R[i][i]=(i,)
                for j in range(i+1,n):
                    l,r=L[i][j-1],R[i+1][j]
                    if blue(word[i],word[j]):
                        if len(l)<1+len(R[i+1][j]): l=(i,)+R[i+1][j]
                        if len(r)<1+len(L[i][j-1]): r=(j,)+L[i][j-1]
                    L[i][j],R[i][j]=l,r
            return max((row[-1] for row in L),key=len)

        models=plain=0
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"prefix flags",len(flags),
                      "suffix cuts",len(extra),"explicit paths",plain,
                      "conflicts",S.accum_stats()['conflicts'],
                      "seconds",round(monotonic()-start,1),flush=True)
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
                    k+=bit(M,w[x])
                ranks[M]=f
            before=len(flags)+len(extra)
            for x,y in combinations(order,2):
                a,b=w[x],w[y]
                if not blue(a,b): continue
                for s in (0,1):
                    top=max(min(ranks[U][x]+1-s,size[V]-ranks[V][y]-bit(V,b)+1)
                            for U,V in opts[a,b,s])
                    top=min(top,t+1)
                    if top<1: continue
                    if 2*top+s>q:
                        flag(x,y,s,top)
                    for D in Cs:
                        if not bit(D,a if s else b): continue
                        f=ranks[D]
                        X=bit(D,a)
                        inside=f[y]-f[x]-X
                        m=max(1,(q+2-s-inside)//2)
                        for h in {m,min(top,t)}:
                            if not m<=h<=top: continue
                            need=q+1-2*h-s
                            if need<=0: continue
                            u=flag(x,y,s,h)
                            for r in {f[x],f[y]-need-X}:
                                k=(u,D,r)
                                if k not in extra:
                                    extra.add(k)
                                    add(-u,ge(D,x,r+1),-ge(D,y,r+need+X))
            if before!=len(flags)+len(extra): continue
            word=[w[x] for x in order]
            p=path(word)
            if len(p)<=q:
                @cache
                def score(i,j,left):
                    if left:
                        return max([1]+[1+score(i+1,k,False) for k in range(i+1,j+1)
                                         if blue(word[i],word[k])])
                    return max([1]+[1+score(k,j-1,True) for k in range(i,j)
                                     if blue(word[k],word[j])])
                exact=max(score(i,n-1,True) for i in range(n))
                red=sum(not any(blue(word[i],word[j]) for i,j in combinations(T,2))
                        for T in combinations(range(n),3))
                assert exact==len(p)==q and red==0
                print("SURVIVOR",t,''.join(map(str,word)),
                      "left-start maximum",exact,"red triangles",red,flush=True)
                return True
            for z in range(0,len(p)-q,2):
                v=[order[i] for i in sorted(p[z:z+q+1])]
                add(*(-lt[x][y] for x,y in zip(v,v[1:])))
                plain+=1
        print("OPEN",t,"models",models,"flags",len(flags),"suffix cuts",len(extra),
              "explicit paths",plain,"conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,b in ((17,155),(18,111)):
    if run(t,b): break
```
