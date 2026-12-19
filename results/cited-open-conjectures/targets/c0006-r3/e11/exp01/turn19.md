```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import cache, cmp_to_key
from time import monotonic
from pysat.solvers import Solver

begin = monotonic()
core = (0, 1, 3, 4, 6)
def blue(a, b):
    return (a-b) % 8 in (0, 1, 2, 6, 7)

def maximum(w):
    n = len(w)
    r = [1]*n
    best = 1
    for i in range(n-2, -1, -1):
        l = 1
        for j in range(i+1, n):
            if blue(w[i], w[j]):
                l, r[j] = max(l, 1+r[j]), max(r[j], 1+l)
        best = max(best, l)
    return best

def seed(t, rev, perm, gaps):
    base = [0,1]*t + [3]*t + [4,6]*t
    if rev: base.reverse()
    cuts = [0, 2*t, 3*t, 5*t]
    w = []
    last = 0
    for a, g in zip(perm, gaps):
        w += base[last:cuts[g]] + [a]
        last = cuts[g]
    return w + base[last:]

for rev in (False, True):
    patterns = [(p,g) for p in permutations((2,5,7))
                for g in combinations_with_replacement(range(4),3)]
    for t in range(2,25):
        patterns = [(p,g) for p,g in patterns if maximum(seed(t,rev,p,g))==2*t+2]
    print("common sharp boundary patterns t=2..24, reverse",rev, "count",len(patterns),
          "first (singleton order, gap indices for 0,2t,3t,5t)",patterns[:1],flush=True)

def solve(t, deadline):
    start = monotonic()
    q = 2*t+1
    w = [a for a in range(8) for _ in range(t if a in core else 1)]
    n = len(w)
    ids = [[i for i in range(n) if w[i]==a] for a in range(8)]
    def members(M): return [a for a in range(8) if M>>a&1]
    def common(M):
        return sum(1<<b for b in range(8) if all(blue(a,b) for a in members(M)))
    rect = [(U,common(U)) for U in range(1,256) if common(U) and common(common(U))==U]
    size = [sum(len(ids[a]) for a in members(M)) for M in range(256)]
    Cs = [U for U,V in rect if U==V and size[U]==q]
    single = [1<<a for a in range(8)]
    pairs = {M & sum(1<<a for a in core) for M in Cs}
    fav = sorted(set(Cs)|pairs|set(single),key=lambda A:(A.bit_count(),size[A]),reverse=True)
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
            for x in ids[a]:
                for y,z in zip(ids[b],ids[b][1:]): add(-lt[x][y],lt[x][z])
            for y in ids[b]:
                for x,z in zip(ids[a],ids[a][1:]): add(-lt[z][y],lt[x][y])
        for a,b,c in combinations(range(8),3):
            for x in ids[a]:
                for y in ids[b]:
                    for z in ids[c]:
                        put([-lt[x][y],-lt[y][z],lt[x][z]])
                        put([lt[x][y],lt[y][z],-lt[x][z]])
        add(lt[ids[5][0]][ids[7][0]])
        @cache
        def ge(M,x,k):
            if k<=0: return 1
            L = size[M]-bool(M>>w[x]&1)
            if k>L: return -1
            if M in single:
                a = M.bit_length()-1
                J = ids[a]
                if a==w[x]: return 1 if x-J[0]>=k else -1
                return lt[J[k-1]][x]
            A = split[M]
            B = M^A
            la,lb = size[A]-bool(A>>w[x]&1),size[B]-bool(B>>w[x]&1)
            u = var()
            for i in range(max(0,k-lb),min(la,k)+1):
                add(-ge(A,x,i),-ge(B,x,k-i),u)
            for i in range(max(0,k-1-lb),min(la,k-1)+1):
                add(ge(A,x,i+1),ge(B,x,k-i),-u)
            return u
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
            at={a:[var() for _ in range(q)] for a in C}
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
                    for x in ids[a]: add(-ge(M,x,p),ge(M,x,p+1),*red)

        masks=sorted({A for U,V in rect for A in (U,V)})
        opts={(a,b,d):[(U,V) for U,V in rect if (V>>b&1 if d else U>>a&1)]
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
        while monotonic()<deadline:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"clique/biclique/path",counts,
                      "conflicts",S.accum_stats()['conflicts'],"s",round(monotonic()-start,1),flush=True)
                return "UNSAT"
            models+=1
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda i,j:0 if i==j else -1 if lt[i][j] in model else 1))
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
                    piv=[]
                    for U,V in opts[a,b,d]:
                        l=ranks[U][x]+1-d
                        r=size[V]-ranks[V][y]-((V>>b)&1)+1
                        if min(l,r)>0: piv.append((min(l,r),U,V))
                    piv.sort(reverse=True)
                    for D in tails[last]:
                        f=ranks[D]
                        X=D>>a&1
                        inside=f[y]-f[x]-X
                        m=max(1,(q+2-d-inside)//2)
                        for top,U,V in piv:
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
                exact=maximum(word)
                red=sum(not any(blue(word[i],word[j]) for i,j in combinations(T,2))
                        for T in combinations(range(n),3))
                assert exact==len(p)==q and red==0
                print("SURVIVOR",t,''.join(map(str,word)),"maximum",exact,"red triangles",red,flush=True)
                return "SAT"
            for z in range(0,len(p)-q,2):
                v=[order[i] for i in sorted(p[z:z+q+1])]
                learn([-lt[x][y] for x,y in zip(v,v[1:])],2)
        print("OPEN",t,"models",models,"clique/biclique/path",counts,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return "OPEN"

for t in (17,18,19):
    if monotonic()>begin+262 or solve(t,begin+277)!="UNSAT": break
```
