```python
from itertools import combinations
from functools import cmp_to_key, cache
from time import monotonic
from pysat.solvers import Solver

def run(t, seconds):
    start = monotonic()
    q = 2*t+1
    core = (0,1,3,4,6)
    w = [a for a in range(8) for _ in range(t if a in core else 1)]
    n = len(w)
    ids = [[v for v in range(n) if w[v]==a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    def members(M): return [a for a in range(8) if M>>a&1]
    def common(M):
        return sum(1<<b for b in range(8) if all(blue(a,b) for a in members(M)))
    rect = [(U,common(U)) for U in range(1,256) if common(U) and common(common(U))==U]
    size = [sum(len(ids[a]) for a in members(M)) for M in range(256)]
    Cs = [U for U,V in rect if U==V and size[U]==q]
    single = [1<<a for a in range(8)]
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
            for x in ids[a]:
                for y,z in zip(ids[b],ids[b][1:]):
                    add(-lt[x][y],lt[x][z])
            for y in ids[b]:
                for x,z in zip(ids[a],ids[a][1:]):
                    add(-lt[z][y],lt[x][y])
        for a,b,c in combinations(range(8),3):
            for x in ids[a]:
                for y in ids[b]:
                    for z in ids[c]:
                        put([-lt[x][y],-lt[y][z],lt[x][z]])
                        put([lt[x][y],lt[y][z],-lt[x][z]])
        add(lt[ids[5][0]][ids[7][0]])
        # Construct only requested thresholds for a prefix count. Reuse
        # a clique or shared core-pair count when extending a type set.
        pairs = {M & sum(1<<a for a in core) for M in Cs}
        fav = sorted(set(Cs)|pairs|set(single), key=lambda A:(A.bit_count(),size[A]),reverse=True)
        split = {M:next((A for A in fav if A!=M and A&M==A),0) for M in range(1,256)}
        @cache
        def ge(M,x,k):
            if k<=0: return 1
            L = size[M]-bool(M>>w[x]&1)
            if k>L: return -1
            if M in single:
                a = M.bit_length()-1
                J = ids[a]
                if a==w[x]:
                    return 1 if x-J[0]>=k else -1
                return lt[J[k-1]][x]
            A=split[M]
            B=M^A
            la=size[A]-bool(A>>w[x]&1)
            lb=size[B]-bool(B>>w[x]&1)
            u=var()
            for i in range(max(0,k-lb),min(la,k)+1):
                add(-ge(A,x,i),-ge(B,x,k-i),u)
            for i in range(max(0,k-1-lb),min(la,k-1)+1):
                add(ge(A,x,i+1),ge(B,x,k-i),-u)
            return u
        # P+{x,y} has one red edge xy. Its two endpoint ranks must be
        # AP-neighbours. This says f_P(x)+f_P(y) is 2t or 2t+1.
        for a,b,x,y in [(0,1,2,7),(3,4,2,5)]:
            P=(1<<a)|(1<<b)
            x,y=ids[x][0],ids[y][0]
            for k in range(2*t+1):
                add(ge(P,x,k+1),ge(P,y,2*t-k))
                add(-ge(P,x,k),-ge(P,y,2*t+2-k))
        seq=[i//2 if i%2==0 else q-i//2 for i in range(q+1)]
        adj=[[] for _ in seq]
        for i,j in zip(seq,seq[1:]):
            adj[i].append(j)
            adj[j].append(i)
        for M in Cs:
            C=members(M)
            at={a:[var() for k in range(q)] for a in C}
            for k in range(q):
                put([at[a][k] for a in C])
                for a,b in combinations(C,2): put([-at[a][k],-at[b][k]])
                for a in C:
                    for x in ids[a]:
                        add(-ge(M,x,k),ge(M,x,k+1),at[a][k])
            for p in range(q+1):
                for a in range(8):
                    if a in C or all(not blue(a,c) for c in C): continue
                    red=[at[c][j-int(j>p)] for j in adj[p] for c in C if not blue(a,c)]
                    for x in ids[a]:
                        add(-ge(M,x,p),ge(M,x,p+1),*red)

        # Only the cross relation of the two exterior pools must be
        # complete blue. Their union need not be a clique.
        masks=sorted({A for U,V in rect for A in (U,V)})
        compatible={(a,b,d):[(U,V) for U,V in rect if (V>>b&1 if d else U>>a&1)]
                    for a in range(8) for b in range(8) for d in (0,1)}
        tails={a:[M for M in Cs if M>>a&1] for a in range(8)}
        models=0
        counts=[0,0,0]
        learned=set()
        def learn(cl,kind):
            key=tuple(sorted({v for v in cl if v!=-1}))
            assert 1 not in key
            if key not in learned:
                put(list(key))
                learned.add(key)
                counts[kind]+=1
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"clique/biclique/path",counts,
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
                    k+=(M>>w[x])&1
                ranks[M]=f
            before=len(learned)
            for x,y in combinations(order,2):
                a,b=w[x],w[y]
                if not blue(a,b): continue
                for d in (0,1):
                    last=a if d else b
                    opts=[]
                    for U,V in compatible[a,b,d]:
                        l=ranks[U][x]+1-d
                        r=size[V]-ranks[V][y]-((V>>b)&1)+1
                        if min(l,r)>0:
                            opts.append((min(l,r),U,V))
                    opts.sort(reverse=True)
                    for D in tails[last]:
                        f=ranks[D]
                        X=D>>a&1
                        inside=f[y]-f[x]-X
                        m=max(1,(q+2-d-inside)//2)
                        for top,U,V in opts:
                            if top<m: break
                            for h in {m,top}:
                                g=[-lt[x][y],-ge(U,x,h-1+d),ge(V,y,size[V]-(V>>b&1)-h+2)]
                                need=q+1-2*h-d
                                if need>0:
                                    g += [ge(D,x,f[x]+1),-ge(D,y,f[x]+need+X)]
                                learn(g,int(U!=V))
            if len(learned)>before: continue
            word=[w[x] for x in order]
            @cache
            def path(i,j,d):
                if not d:
                    return max([(i,)]+[(i,)+path(i+1,k,1) for k in range(i+1,j+1)
                                       if blue(word[i],word[k])],key=len)
                return max([(j,)]+[(j,)+path(k,j-1,0) for k in range(i,j)
                                   if blue(word[k],word[j])],key=len)
            p=max((path(i,n-1,0) for i in range(n)),key=len)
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
            for z in range(0,len(p)-q,2):
                v=[order[i] for i in sorted(p[z:z+q+1])]
                learn([-lt[x][y] for x,y in zip(v,v[1:])],2)
        print("OPEN",t,"models",models,"clique/biclique/path",counts,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,b in ((10,17),(15,92),(16,85),(18,58)):
    if run(t,b): break
```
