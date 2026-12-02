```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Cycle of h hubs; each remaining core vertex is a leaf on one specified
# side. At least two distinct hubs have leaves on BOTH sides.
C = range(4)
P = list(permutations(C))
pmask = [[sum(1 << s[x] for x in C if m >> x & 1) for m in range(16)] for s in P]

@lru_cache(None)
def compositions(n,k):
    if k == 1:
        return ((n,),)
    return tuple((i,)+t for i in range(n+1) for t in compositions(n-i,k-1))

@lru_cache(None)
def rows(k):
    def go(w):
        if len(w) == k:
            if w[-1] != 0:
                yield w
        else:
            for x in range(min(4,max(w)+2)):
                if x != w[-1]:
                    yield from go(w+(x,))
    return tuple(go((0,)))

@lru_cache(None)
def tri(a,b):
    if b-a < 2:
        return ((),)
    return tuple(L+R+((a,i,b),) for i in range(a+1,b)
                 for L in tri(a,i) for R in tri(i,b))

@lru_cache(None)
def caps(k):
    fs = list(tri(0,k-1)) + [tuple((i,(i+1)%k,k) for i in range(k))]
    ans = []
    for z,T in enumerate(fs):
        bits = 0
        for i,w in enumerate(rows(k)):
            if (len(set(w)) < 4 if z == len(fs)-1 else
                all(len({w[a],w[b],w[c]}) == 3 for a,b,c in T)):
                bits |= 1 << i
        assert bits
        ans.append((T,bits))
    return ans

def eachbit(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def geom(h,A,B,ia,ib):
    n = h+sum(A)+sum(B)
    p,q = max(4,sum(A)),max(4,1+sum(B))
    F = []
    nxt = h
    parents = []
    for inside,V,off,k,extra,at in (
        (True,A,n,p,p-sum(A),ia),(False,B,n+p,q,q-1-sum(B),ib)):
        W = []
        advances = []
        for u in (range(h) if inside else reversed(range(h))):
            W.append(u)
            advances.append(extra if u == at else 0)
            for _ in range(V[u]):
                W.extend((nxt,u))
                advances.extend((1,0))
                parents.append(u)
                nxt += 1
        j = 0
        for i,u in enumerate(W):
            for _ in range(advances[i]):
                F.append((u,off+j%k,off+(j+1)%k))
                j += 1
            if inside or i+1 < len(W):
                F.append((u,W[(i+1)%len(W)],off+j%k))
        assert j == k-(not inside)
    assert nxt == n
    return n,p,q,F,parents

def makebase(n,p,q,F,ap,aq):
    N = n+p+q
    T = list(F)
    for k,off,idx in ((p,n,ap),(q,n+p,aq)):
        fs = caps(k)[idx][0]
        T.extend(tuple(off+x if x<k else N for x in f) for f in fs)
        N += int(any(k in f for f in fs))
    return T,N

def inspect(T,N):
    links = [defaultdict(set) for _ in range(N)]
    E = Counter()
    if len(set(tuple(sorted(t)) for t in T)) != len(T):
        return
    for f in T:
        if len(set(f)) != 3:
            return
        E.update(tuple(sorted(e)) for e in combinations(f,2))
        for i,v in enumerate(f):
            a,b = f[i-1],f[i-2]
            links[v][a].add(b)
            links[v][b].add(a)
    if max(E.values())>2 or N-len(E)+len(T)!=1:
        return
    def conn(g):
        if not g:
            return False
        seen = set()
        todo = [next(iter(g))]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(g[u]-seen)
        return len(seen)==len(g)
    rim = defaultdict(set)
    for (a,b),m in E.items():
        if m==1:
            rim[a].add(b)
            rim[b].add(a)
    if not conn(rim) or any(len(s)!=2 for s in rim.values()):
        return
    for u,g in enumerate(links):
        ds = [len(s) for s in g.values()]
        if not conn(g) or max(ds)>2 or ds.count(1)!=2*(u in rim):
            return
    return [set(g) for g in links],set(rim)

@lru_cache(None)
def hubtables(h):
    words = list(product(C,repeat=h))
    unit = [[sum(1<<j for j,w in enumerate(words) if m>>w[u]&1)
             for m in range(16)] for u in range(h)]
    need = {}
    for u in range(h):
        for d in (1,2,3):
            for m in range(16):
                need[u,d,m] = sum(1<<j for j,w in enumerate(words)
                    if (m | 1<<w[(u-1)%h] | 1<<w[(u+1)%h]).bit_count() >= d)
    return unit,need

def sigs(h,n,off,k,nb,parents,relative):
    # A leaf sees its hub and exactly two consecutive terminals: these
    # two colors are forbidden at the hub. Record the hub's OWN seen
    # terminal colors separately; its leaves' colors are still free.
    cols = [[v-off for v in ns if off<=v<off+k] for ns in nb[:n]]
    out = []
    for w in rows(k):
        masks = [sum(1<<x for x in {w[i] for i in cc}) for cc in cols]
        forbidden = [0]*h
        for l,u in enumerate(parents,h):
            if masks[l]:
                assert len(cols[l])==2 and masks[l].bit_count()==2
                forbidden[u] |= masks[l]
        raw = tuple(forbidden+masks[:h])
        if relative:
            out.append(tuple(dict.fromkeys(tuple(t[x] for x in raw) for t in pmask)))
        else:
            out.append(raw)
    return out

def join(h,L,degs,inner,outer):
    unit,need = hubtables(h)
    allbits = unit[0][15]
    # Given the two adjacent cycle colors, L[u] leaves can independently
    # supply up to L[u] missing colors to u and affect no other demand.
    constraints = [(u,min(3,degs[u])-L[u]) for u in range(h)
                   if min(3,degs[u])-L[u] >= 2]
    J = []
    for a in inner:
        m = 0
        for j,orbit in enumerate(outer):
            for b in orbit:
                candidates = allbits
                for u in range(h):
                    candidates &= unit[u][15^(a[u]|b[u])]
                    if not candidates:
                        break
                if not candidates:
                    continue
                for u,d in constraints:
                    candidates &= need[u,d,a[h+u]|b[h+u]]
                    if not candidates:
                        break
                if candidates:
                    m |= 1<<j
                    break
        J.append(m)
    return J

def direct(n,p,q,F,i,j):
    T,N = makebase(n,p,q,F,i,j)
    nb,rim = inspect(T,N)
    M = [t for t,f in enumerate(T) if min(f)>=n]
    assert set().union(*(set(T[t]) for t in M))==set(range(n,N))
    for k,t in enumerate(M,N):
        nb.append(set(T[t]))
        for v in T[t]:
            nb[v].add(k)
    def x(v,c):
        return 1+4*v+c
    cnf = []
    for v,ne in enumerate(nb):
        cnf.append([x(v,c) for c in C])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in combinations(C,2))
        for bad in combinations(C,min(3,len(ne))-1):
            cnf.append([x(t,c) for t in ne for c in C if c not in bad])
    with Solver(name='g3',bootstrap_with=cnf) as s:
        if not s.solve():
            return T,M,None
        model = set(s.get_model())
        w = [next(c for c in C if x(v,c) in model) for v in range(len(nb))]
    assert all(len({w[v] for v in ne})>=min(3,len(ne)) for ne in nb)
    return T,M,''.join(map(str,w))

def fct_test(J,p,q):
    # Actual cap row sets must hit every auxiliary planar cap table
    # (glue them on opposite sides of the same ring and four-color).
    # If two hitting sets cannot avoid J, ALL planar disk caps work.
    A = [m for _,m in caps(p)]
    B = [m for _,m in caps(q)]
    for a in A:
        common = (1<<len(rows(q)))-1
        for i in eachbit(a):
            common &= J[i]
        if any(b & ~common == 0 for b in B):
            return 'single_rectangle'
    nr = len(J)
    cnf = [[i+1 for i in eachbit(a)] for a in A]
    cnf += [[nr+j+1 for j in eachbit(b)] for b in B]
    cnf += [[-i-1,-nr-j-1] for i,z in enumerate(J) for j in eachbit(z)]
    with Solver(name='g3',bootstrap_with=cnf) as s:
        return 'unresolved' if s.solve() else 'hitting_unsat'

params = []
for n in (8,9,10):
    for h in (3,4,5):
        for ab in compositions(n-h,2*h):
            A,B = ab[:h],ab[h:]
            if sum(bool(a and b) for a,b in zip(A,B))<2:
                continue
            D = 2*(n-h)+sum(a+b==0 for a,b in zip(A,B))
            if D<n+2:
                continue
            for ia in range(h) if sum(A)<4 else (-1,):
                for ib in range(h) if 1+sum(B)<4 else (-1,):
                    params.append((h,A,B,ia,ib))
Random(140409).shuffle(params)
stats = Counter()
orders = Counter()
sizes = Counter()
proofs = Counter()
worst = unresolved = firstcross = None
t0 = monotonic()
for param in params:
    if monotonic()-t0 > 245:
        break
    stats['tried'] += 1
    h,A,B,ia,ib = param
    L = tuple(a+b for a,b in zip(A,B))
    n,p,q,F,parents = geom(*param)
    T,N = makebase(n,p,q,F,0,0)
    chk = inspect(T,N)
    if chk is None:
        continue
    nb,rim = chk
    assert rim & set(range(h))
    assert {v for f in T if min(f)>=n for v in f}==set(range(n,N))
    assert all(nb[l]&set(range(n))=={u} and len(nb[l])==3 for l,u in enumerate(parents,h))
    assert all(nb[u]&set(range(h))=={(u+1)%h,(u-1)%h} for u in range(h))
    orders[n] += 1
    sizes[p,q] += 1
    I = sigs(h,n,n,p,nb,parents,False)
    O = sigs(h,n,n+p,q,nb,parents,True)
    J = join(h,L,list(map(len,nb[:h])),I,O)
    live = 0
    for m in J:
        live |= m
    good = sum(m.bit_count() for m in J)
    cross = sum(bool(m) for m in J)*live.bit_count()-good
    stats.update(geometries=1,orbit_pairs=len(I)*len(O),good=good,
                 cross_bad=cross,has_cross=int(cross>0))
    if cross and firstcross is None:
        i,j = next((i,j) for i,m in enumerate(J) if m for j in eachbit(live & ~m))
        firstcross = param,rows(p)[i],rows(q)[j],cross
    proof = fct_test(J,p,q)
    proofs[proof] += 1
    if proof=='unresolved' and unresolved is None:
        unresolved = param,J
    for i,(_,a) in enumerate(caps(p)):
        for j,(_,b) in enumerate(caps(q)):
            cnt = sum((J[z]&b).bit_count() for z in eachbit(a))
            den = a.bit_count()*b.bit_count()
            stats['actual_cap_pairs'] += 1
            if not cnt:
                T,M,w = direct(n,p,q,F,i,j)
                print('EMPTY JOIN',param,'bounded faces',T,'center indices',M,
                      'unrestricted expanded witness',w,flush=True)
                assert w is None
                raise SystemExit
            if worst is None or cnt*worst[1]<worst[0]*den:
                worst = cnt,den,param,i,j
print('parameter records',len(params),'completed',stats['tried']==len(params),
      'orders',dict(orders),'port sizes',dict(sizes))
print('exact join',dict(stats),'arbitrary-filling certificates',dict(proofs))
print('first cross conflict',firstcross,'first unresolved hitting test',unresolved)
if worst:
    cnt,den,param,i,j = worst
    n,p,q,F,_ = geom(*param)
    T,M,w = direct(n,p,q,F,i,j)
    print('sparsest actual join',cnt,den,str(Fraction(cnt,den)),
          'parameters',param,'cap indices',i,j,'bounded faces',T,'center indices',M,'witness',w)
```
