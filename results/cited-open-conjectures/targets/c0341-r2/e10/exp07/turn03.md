```python
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from pysat.solvers import Solver

def edge(u,v):
    return (u,v) if u < v else (v,u)

def seed(k,t):
    q = 2*k+1
    n = q*(t+1)+2
    F = []
    for side in (0,1):
        disk = [tuple(range(n))[::1 if side == 0 else -1]]
        for i in range(1,t+1):
            u = (side-i)%n
            v = (u+q*i+1)%n
            j, = [j for j,f in enumerate(disk) if u in f and v in f]
            f = disk.pop(j)
            a,b = sorted((f.index(u),f.index(v)))
            disk.extend((f[a:b+1],f[b:]+f[:a+1]))
        F.extend(disk)
    return n,F

def incidence(F):
    D = defaultdict(list)
    for i,f in enumerate(F):
        assert len(f) == len(set(f))
        for u,v in zip(f,f[1:]+f[:1]):
            D[edge(u,v)].append((i,u,v))
    assert all(len(z)==2 and z[0][1:]==z[1][1:][::-1] for z in D.values())
    return D

def moves(F,D,focus=None):
    out = []
    for old,((i,u,v),(j,_,_)) in D.items():
        if focus is not None and i not in focus and j not in focus:
            continue
        f,g = F[i],F[j]
        if len(set(f)&set(g)) != 2:
            continue
        a,b = f.index(v),g.index(u)
        f,g = f[a:]+f[:a],g[b:]+g[:b]
        rim,h = f+g[1:-1],len(f)-1
        assert len(set(rim))==len(rim)==2*h
        for a in range(h):
            p = rim[a:]+rim[:a]
            new = edge(p[0],p[h])
            if new not in D:
                out.append((i,j,old,new,p[:h+1],p[h:]+p[:1]))
    return out

def apply(F,m):
    i,j,_,_,f,g = m
    Y = F.copy()
    Y[i],Y[j] = f,g
    return Y

def adjacent(n,E):
    A = [0]*n
    for u,v in E:
        assert 0 <= u < v < n
        A[u] |= 1<<v
        A[v] |= 1<<u
    return A

def walk(A,u,k):
    s = 1<<u
    for _ in range(k):
        z = 0
        while s:
            a = s&-s
            z |= A[a.bit_length()-1]
            s ^= a
        s = z
    return s

def valid(A,new,k):
    return all(not (walk(A,u,k)&walk(A,v,k)) for u,v in new)

def ham(n,E):
    ids = {uv:i for i,uv in enumerate(sorted(E),1)}
    inc = [[] for _ in range(n)]
    for (u,v),i in ids.items():
        inc[u].append(i)
        inc[v].append(i)
    with Solver(name='g3') as S:
        for a in inc:
            if len(a)<2:
                return False
            for j in range(len(a)):
                S.add_clause(a[:j]+a[j+1:])
            for tri in combinations(a,3):
                S.add_clause([-i for i in tri])
        while S.solve():
            model = set(S.get_model())
            B = [[] for _ in range(n)]
            for (u,v),i in ids.items():
                if i in model:
                    B[u].append(v)
                    B[v].append(u)
            assert all(len(a)==2 for a in B)
            rem = set(range(n))
            while rem:
                comp = {rem.pop()}
                stack = list(comp)
                while stack:
                    for v in B[stack.pop()]:
                        if v in rem:
                            rem.remove(v)
                            comp.add(v)
                            stack.append(v)
                if len(comp)==n:
                    return True
                S.add_clause([i for (u,v),i in ids.items() if (u in comp)!=(v in comp)])
    return False

def independence(A,order):
    n = len(A)
    future = [0]*(n+1)
    for i in reversed(range(n)):
        future[i] = future[i+1] | A[order[i]]
    # For each live frontier retain the largest cardinality attained.
    dp = {0:0}
    for i,v in enumerate(order):
        d = {}
        for mask,a in dp.items():
            z = mask & future[i+1]
            if a > d.get(z,-1):
                d[z] = a
            if not (mask & A[v]):
                z |= (1<<v) & future[i+1]
                if a+1 > d.get(z,-1):
                    d[z] = a+1
        dp = d
    return dp[0]

def coloring(n,E,k):
    q = 2*k+1
    def var(v,c):
        return v*q+c+1
    rootnext = min(v if u==0 else u for u,v in E if u==0 or v==0)
    # First try an ordinary cycle homomorphism, then the actual Kneser target.
    for target in ('cycle','Kneser'):
        with Solver(name='g3') as S:
            for v in range(n):
                xs = [var(v,c) for c in range(q)]
                h = 1 if target=='cycle' else k
                for c in combinations(xs,q-h+1):
                    S.add_clause(list(c))
                for c in combinations(xs,h+1):
                    S.add_clause([-i for i in c])
            if target=='cycle':
                for u,v in E:
                    for c in range(q):
                        for x,y in ((u,v),(v,u)):
                            S.add_clause([-var(x,c),var(y,(c-1)%q),var(y,(c+1)%q)])
                S.add_clause([var(0,0)])
                S.add_clause([var(rootnext,1)])
            else:
                for u,v in E:
                    for c in range(q):
                        S.add_clause([-var(u,c),-var(v,c)])
                for c in range(k):
                    S.add_clause([var(0,c)])
                    S.add_clause([var(rootnext,k+c)])
            if S.solve():
                M = set(S.get_model())
                phi = [{c for c in range(q) if var(v,c) in M} for v in range(n)]
                if target=='cycle':
                    phi = [{(k*next(iter(x))+j)%q for j in range(k)} for x in phi]
                assert all(len(x)==k for x in phi)
                assert all(phi[u].isdisjoint(phi[v]) for u,v in E)
                return target
    return 'unresolved_fractional'

def run(k,t):
    q,L,s = 2*k+1,2*k+3,t+1
    n,F = seed(k,t)
    D = incidence(F)
    E = frozenset(D)
    assert len(E)==L*s and len(F)==2*s and all(len(f)==L for f in F)
    assert valid(adjacent(n,E),E,k)
    b = k*s+1
    # Unit-cost Lemma 1 supplies an edge bipartizer of size at most s.
    # Delete one endpoint per edge: the larger bipartition has >= b vertices.
    assert (n-s+1)//2 == b
    H = {edge(i,(i+1)%n) for i in range(n)}
    squares = []
    for i in range(1,t+1):
        a,b0,c,d = (-i)%n,(1-i)%n,(q-1)*i+1,(q-1)*i+2
        squares.append(({edge(a,b0),edge(c,d)},{edge(a,c),edge(b0,d)}))
    fixed = H.difference(*(p for p,_ in squares))
    order = [0]+[v for i in range(1,t+1)
                 for v in [n-i,*range((q-1)*(i-1)+1,(q-1)*i+1)]]
    order += list(range((q-1)*t+1,n-t))
    assert sorted(order)==list(range(n))
    opts = moves(F,D)
    assert all(valid(adjacent(n,(E-{m[2]})|{m[3]}),[m[3]],k) for m in opts)
    cache = {}
    seen = defaultdict(set)
    counts,alphas = defaultdict(Counter),defaultdict(Counter)
    def test(name,R,path):
        key = (E-R,R-E)
        if key in seen[name]:
            return
        seen[name].add(key)
        if key not in cache:
            A = adjacent(n,R)
            if not valid(A,R-E,k):
                ans = ('short_odd',None)
            elif ((fixed <= R and all(x<=R or y<=R for x,y in squares)) or ham(n,R)):
                ans = ('Hamiltonian',None)
            else:
                ff = F
                for m in path:
                    ff = apply(ff,m)
                assert frozenset(incidence(ff))==R and all(len(f)==L for f in ff)
                alpha = independence(A,order)
                assert alpha >= b
                ans = (coloring(n,R,k),alpha)
                if ans[0]=='unresolved_fractional':
                    print("needs fractional check",k,t,[(m[2],m[3]) for m in path],flush=True)
            cache[key] = ans
        result,a = cache[key]
        counts[name][result] += 1
        if a is not None:
            alphas[name][a] += 1
    for m in opts:
        f1 = apply(F,m)
        E1 = (E-{m[2]})|{m[3]}
        for z in moves(f1,incidence(f1),m[:2]):
            R = (E1-{z[2]})|{z[3]}
            if R != E:
                test('all_overlapping_two',R,[m,z])
    # Reproduce the first run's 24 longer walks per parameter.
    rng = Random(10000*k+t)
    for _ in range(96):
        pool = opts.copy()
        rng.shuffle(pool)
    for rep in range(24):
        ff,R,path,visited = F,E,[],{E}
        for step in range(10):
            pool = moves(ff,incidence(ff))
            rng.shuffle(pool)
            for m in pool:
                if path and set(path[-1][:2]).isdisjoint(m[:2]):
                    continue
                ne = (R-{m[2]})|{m[3]}
                if ne in visited or not valid(adjacent(n,ne),[m[3]],k):
                    continue
                ff,R = apply(ff,m),ne
                visited.add(R)
                path.append(m)
                break
            else:
                break
        if len(path)>=2:
            test('ten_step_sample',R,path)
    print("A",k,t,"b",b,flush=True)
    for name in counts:
        print(name,len(seen[name]),dict(counts[name]),"exact nonham alpha",
              dict(sorted(alphas[name].items())),flush=True)

for k,t in [(2,7)]+[(3,t) for t in range(4,11)]:
    run(k,t)
```
