```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from pysat.solvers import Solver

# Compute each side independently. Its outer interface with the other side
# is the core triangle 012; the other ring borders a centered filling.
rng = Random(140411)
C = range(4)
hubwords = ((0,1,2),(0,0,1),(0,1,0),(0,1,1),(0,0,0))
subsets = sorted(range(8), key=int.bit_count, reverse=True)

@lru_cache(None)
def rows(k):
    def go(w):
        if len(w) == k:
            if w[-1] != 0:
                yield w
        else:
            for c in range(min(4,max(w)+2)):
                if c != w[-1]:
                    yield from go(w+(c,))
    return tuple(go((0,)))

@lru_cache(None)
def triang(i,j):
    if j-i < 2:
        return ((),)
    return tuple(L+R+((i,t,j),) for t in range(i+1,j)
                 for L in triang(i,t) for R in triang(t,j))

@lru_cache(None)
def caps(k):
    ans = []
    for T in triang(0,k-1):
        ans.append(tuple(j for j,w in enumerate(rows(k))
                         if all(len({w[a],w[b],w[c]})==3 for a,b,c in T)))
    ans.append(tuple(j for j,w in enumerate(rows(k)) if max(w)<3))
    return ans

def inspect(T,N):
    E = Counter()
    lk = [defaultdict(set) for _ in range(N)]
    if len(set(tuple(sorted(f)) for f in T)) != len(T):
        return
    for f in T:
        if len(set(f)) != 3:
            return
        E.update(tuple(sorted(e)) for e in combinations(f,2))
        for i,u in enumerate(f):
            v,w = f[i-1],f[i-2]
            lk[u][v].add(w)
            lk[u][w].add(v)
    if max(E.values())>2 or N-len(E)+len(T)!=1:
        return
    def conn(g):
        if not g:
            return False
        seen,todo = set(),[next(iter(g))]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(g[u]-seen)
        return len(seen)==len(g)
    rim = defaultdict(set)
    for (u,v),m in E.items():
        if m==1:
            rim[u].add(v)
            rim[v].add(u)
    if not conn(rim) or any(len(s)!=2 for s in rim.values()):
        return
    for u,g in enumerate(lk):
        ds = [len(s) for s in g.values()]
        if not conn(g) or max(ds)>2 or ds.count(1)!=2*(u in rim):
            return
    return [set(g) for g in lk],set(rim)

def make(b,inside):
    off = 3+b
    walk = [0,1,2] if inside else [0,2,1]
    deg = [2]*3
    dep = [0]*3
    for v in range(3,off):
        pref = rng.random()
        ix = list(range(len(walk)))
        if pref < .35:
            ix = [i for i in ix if deg[walk[i]]==max(deg[x] for x in walk)]
        elif pref < .55 and v>3:
            ix = [i for i in ix if walk[i]>=3]
        j = rng.choice(ix)
        u = walk[j]
        deg[u] += 1
        deg.append(1)
        dep.append(dep[u]+1)
        walk[j+1:j+1] = [v,u]
    if not inside:
        paths = []
        for j in range(len(walk)):
            vis = {walk[j]}
            for t in range(1,len(walk)):
                v = walk[(j+t)%len(walk)]
                if v in vis:
                    break
                vis.add(v)
                paths.append((j,t))
        j,t = rng.choice(paths)
        walk = [walk[(j+t+i)%len(walk)] for i in range(len(walk)-t+1)]
    k = rng.choice((3,4,4,5,5,6))
    adv = [int((inside or 0<i<len(walk)-1) and
               walk[i-1]==walk[(i+1)%len(walk)]) for i in range(len(walk))]
    rem = k-(not inside)-sum(adv)
    if rem<0:
        return
    for _ in range(rem):
        adv[rng.randrange(len(adv))]+=1
    F = []
    t = 0
    for i,u in enumerate(walk):
        for _ in range(adv[i]):
            F.append((u,off+t%k,off+(t+1)%k))
            t+=1
        if inside or i+1<len(walk):
            F.append((u,walk[(i+1)%len(walk)],off+t%k))
    T = F+[(off,off+i,off+i+1) for i in range(1,k-1)]
    if not inside:
        T.append((0,1,2))
    chk = inspect(T,off+k)
    if chk is None:
        return
    nb,rim = chk
    if inside:
        assert rim=={0,1,2}
    else:
        assert rim & set(range(off))
    assert all(len(nb[u]&set(range(off)))==deg[u] for u in range(off))
    assert {v for f in T if min(f)>=off for v in f}==set(range(off,off+k))
    return (b,k,max(dep),tuple(deg),tuple(walk),tuple(adv),tuple(F)),nb

def var(u,c):
    return 4*u+c+1

def side_table(g,nb):
    b,k,depth,deg,walk,adv,F = g
    off = 3+b
    N = off+k
    cnf = []
    for u in range(N):
        cnf.append([var(u,c) for c in C])
        cnf.extend([-var(u,c),-var(u,d)] for c,d in combinations(C,2))
    gates = [4*N+1+i for i in range(3)]
    for u,ns in enumerate(nb[:off]):
        # A requested hub must actually see three on THIS side, including
        # its two cycle neighbors. Nonhub demands use their actual degree.
        d = 3 if u<3 else min(3,len(ns))
        for bad in combinations(C,d-1):
            cnf.append(([-gates[u]] if u<3 else [])+
                       [var(v,c) for v in ns for c in C if c not in bad])
    rsel = []
    for j,w in enumerate(rows(k)):
        s = 4*N+4+j
        rsel.append(s)
        for a,b0 in combinations(range(k),2):
            for c in C:
                # Equality implication is sufficient in one direction by one-hotness.
                cnf.append([-s,-var(off+a,c),
                            var(off+b0,c) if w[a]==w[b0] else -var(off+b0,c)])
    tab = [0]*len(rsel)
    with Solver(name='g3',bootstrap_with=cnf) as S:
        for i,w in enumerate(hubwords):
            fixed = [var(u,c) for u,c in enumerate(w)]
            for j,s in enumerate(rsel):
                ok = 0
                for m in subsets:
                    if ok>>m&1:
                        continue
                    if S.solve(assumptions=fixed+[s]+[gates[u] for u in range(3) if m>>u&1]):
                        ok |= sum(1<<t for t in range(8) if t&m==t)
                tab[j] |= ok<<(8*i)
    allbits = (1<<40)-1
    robust = 0
    for rr in caps(k):
        common = allbits
        for j in rr:
            common &= tab[j]
        robust |= common
    return robust,tab

def flip(t):
    return sum(1<<(8*i+7-m) for i in range(5) for m in range(8) if t>>(8*i+m)&1)

data = [[],[]]
for orient in range(2):
    for b in (2,3,4,5):
        seen = set()
        for attempt in range(3000):
            if len(seen)>=60:
                break
            v = make(b,orient==0)
            if v is None:
                continue
            g,nb = v
            key = g[1],tuple(sorted(tuple(sorted(f)) for f in g[-1]))
            if key in seen:
                continue
            seen.add(key)
            robust,tab = side_table(g,nb)
            data[orient].append((g,robust,flip(robust),tuple(tab)))
    print('side',orient,'records',len(data[orient]),'robust table types',
          len({s[1] for s in data[orient]}),flush=True)

st = Counter()
depths = Counter()
orders = Counter()
unres = []
unres_types = Counter()
for gi,ri,_,ti in data[0]:
    for go,ro,fo,to in data[1]:
        a,b = gi[0],go[0]
        n = 3+a+b
        depth = max(gi[2],go[2])
        if n not in (8,9,10) or depth<2:
            continue
        di,do = gi[3],go[3]
        ds = tuple(di[u]+do[u]-2 for u in range(3))+di[3:]+do[3:]
        D = sum(max(0,3-d) for d in ds)
        if D<n+2:
            continue
        st['geometries']+=1
        orders[n]+=1
        depths[depth]+=1
        z = ri&fo
        if z:
            st['all_fillings_certified']+=1
            if z&255:
                st['rainbow_cycle_suffices']+=1
            if not (z&255):
                st['certificate_requires_repeated_cycle_color_in_this_test']+=1
        else:
            st['uniform_test_inconclusive']+=1
            unres_types[ri,ro]+=1
            if len(unres)<3:
                unres.append((gi[:-1],go[:-1],D,ri,ro))
print('orders',dict(orders),'max branch depths',dict(depths),'stats',dict(st))
print('inconclusive table-type pairs',len(unres_types),'first parameters',unres)
```
