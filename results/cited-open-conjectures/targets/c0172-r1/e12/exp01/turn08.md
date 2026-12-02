```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Put three or four pendant core vertices on the rim as isolated contacts.
# Each has exactly three neighbors: its parent and one terminal from EACH
# adjacent exterior filling. Their constraints close a cycle of fillings.
rng = Random(140413)
C = range(4)

@lru_cache(None)
def rows(k):
    def go(w):
        if len(w) == k:
            if w[-1]:
                yield w
        else:
            for c in range(min(4,max(w)+2)):
                if c != w[-1]:
                    yield from go(w+(c,))
    return tuple(go((0,)))

@lru_cache(None)
def tri(a,b):
    if b-a < 2:
        return ((),)
    return tuple(L+R+((a,i,b),) for i in range(a+1,b)
                 for L in tri(a,i) for R in tri(i,b))

@lru_cache(None)
def caps(k):
    pool = [(0,F) for F in tri(0,k-1)]
    pool += [(1,tuple((i,(i+1)%k,k) for i in range(k)))]
    for a,b in combinations(range(k),2):
        F = [(i,(i+1)%k,k+int(not a<=i<b)) for i in range(k)]
        F += [(a,k,k+1),(b,k,k+1)]
        pool.append((2,tuple(F)))
    ans = {}
    for m,F in pool:
        E = set(tuple(sorted(e)) for f in F for e in combinations(f,2))
        ids = tuple(j for j,w in enumerate(rows(k))
                    if any(all(z[a]!=z[b] for a,b in E)
                           for z in (w+c for c in product(C,repeat=m))))
        assert ids
        ans.setdefault(ids,(m,F))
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
            v,w=f[i-1],f[i-2]
            lk[u][v].add(w)
            lk[u][w].add(v)
    if max(E.values())>2 or N-len(E)+len(T)!=1:
        return
    def conn(g):
        if not g:
            return False
        seen,todo=set(),[next(iter(g))]
        while todo:
            u=todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(g[u]-seen)
        return len(seen)==len(g)
    rim=defaultdict(set)
    for (u,v),m in E.items():
        if m==1:
            rim[u].add(v)
            rim[v].add(u)
    if not conn(rim) or any(len(s)!=2 for s in rim.values()):
        return
    for u,g in enumerate(lk):
        d=[len(s) for s in g.values()]
        if not conn(g) or max(d)>2 or d.count(1)!=2*(u in rim):
            return
    return [set(g) for g in lk],set(rim)

def make(m):
    n=rng.choice((8,9,10))
    h=rng.choice((3,4,5))
    if n<h+m+1:
        return
    W=[list(range(h)),[0]+list(range(h-1,0,-1))]
    deg=[2]*h
    par={}
    ni=rng.randint(1,n-h-m)
    for v in range(h,n):
        w=W[int(v>=h+ni)]
        ix=list(range(len(w)))
        if rng.random()<.45:
            mx=max(deg[u] for u in w)
            ix=[j for j in ix if deg[w[j]]==mx]
        j=rng.choice(ix)
        u=w[j]
        deg[u]+=1
        deg.append(1)
        par[v]=u
        w[j+1:j+1]=[v,u]
    D=sum(max(0,3-d) for d in deg)
    if D<n+2:
        return
    I,O=W
    ix=[i for i,v in enumerate(O) if deg[v]==1]
    if len(ix)<m:
        return
    ix=sorted(rng.sample(ix,m))
    walks=[I]+[(O+O)[i:j+1] for i,j in zip(ix,ix[1:]+[ix[0]+len(O)])]
    contacts=[O[i] for i in ix]
    ks=[4]*(m+1)
    if m==3:
        t=rng.randrange(m+1)
        ks[t]=rng.choice((4,5,5,6))
        if ks[t]<=5 and rng.random()<.35:
            ks[(t+rng.randrange(1,m+1))%(m+1)]=5
    ks=tuple(ks)
    off=n
    F=[]
    advances=[]
    for j,(k,w) in enumerate(zip(ks,walks)):
        closed=j==0
        A=[int((closed or 0<i<len(w)-1) and w[i-1]==w[(i+1)%len(w)])
           for i in range(len(w))]
        rem=k-(not closed)-sum(A)
        if rem<0:
            return
        locations=list(range(len(w))) if closed else list(range(1,len(w)-1))
        if not locations:
            return
        for _ in range(rem):
            A[rng.choice(locations)]+=1
        z=0
        for i,u in enumerate(w):
            for _ in range(A[i]):
                F.append((u,off+z%k,off+(z+1)%k))
                z+=1
            if closed or i<len(w)-1:
                F.append((u,w[(i+1)%len(w)],off+z%k))
        off+=k
        advances.append(A)
    return n,h,D,ks,F,walks,advances,contacts,par

def base(n,ks,F,fills):
    N=n+sum(ks)
    T=list(F)
    off=n
    for k,(m,ff) in zip(ks,fills):
        T.extend(tuple(off+t if t<k else N+t-k for t in f) for f in ff)
        N+=m
        off+=k
    ck=inspect(T,N)
    if ck is None:
        return
    nb,rim=ck
    M=[i for i,f in enumerate(T) if min(f)>=n]
    assert {v for i in M for v in T[i]}==set(range(n,N))
    return T,M,nb,rim

def x(v,c):
    return 1+4*v+c

def onehot(N):
    return [[x(v,c) for c in C] for v in range(N)]+[
        [-x(v,c),-x(v,d)] for v in range(N) for c,d in combinations(C,2)]

@lru_cache(None)
def tensor(ks):
    ss=list(product(*(range(len(rows(k))) for k in ks)))
    slices=[[0]*len(rows(k)) for k in ks]
    for i,t in enumerate(ss):
        for d,j in enumerate(t):
            slices[d][j] |= 1<<i
    choices=[]
    for k,sl in zip(ks,slices):
        choices.append([(sum(sl[z] for z in a),f) for a,f in caps(k).items()])
    return ss,choices

def exact(n,ks,nb):
    ss,_=tensor(ks)
    cnf=onehot(len(nb))
    for ne in nb[:n]:
        for bad in combinations(C,min(3,len(ne))-1):
            cnf.append([x(v,c) for v in ne for c in C if c not in bad])
    off=n
    sid=4*len(nb)+1
    assumptions=[]
    for d,k in enumerate(ks):
        sel=[]
        for w in rows(k):
            if d==0:
                sel.append([x(off+i,c) for i,c in enumerate(w)])
            else:
                s=sid
                sid+=1
                for a,b in combinations(range(k),2):
                    for c in C:
                        cnf.append([-s,-x(off+a,c),
                                    x(off+b,c) if w[a]==w[b] else -x(off+b,c)])
                sel.append([s])
        assumptions.append(sel)
        off+=k
    with Solver(name='g3',bootstrap_with=cnf) as S:
        J=0
        for i,t in enumerate(ss):
            a=[lit for d,j in enumerate(t) for lit in assumptions[d][j]]
            if S.solve(assumptions=a):
                J |= 1<<i
    return J

def direct(n,ks,F,fills):
    T,M,nb,_=base(n,ks,F,fills)
    for i in M:
        z=len(nb)
        nb.append(set(T[i]))
        for v in T[i]:
            nb[v].add(z)
    cnf=onehot(len(nb))
    for ne in nb:
        if len(ne)==2:
            a,b=ne
            cnf.extend([-x(a,c),-x(b,c)] for c in C)
        elif len(ne)>=3:
            for d in (1,2,3):
                for part in ((0,d),tuple(c for c in C if c not in (0,d))):
                    cnf.append([x(v,c) for v in ne for c in part])
    with Solver(name='g4',bootstrap_with=cnf) as S:
        if not S.solve():
            return T,M,None
        model=set(S.get_model())
        w=[next(c for c in C if x(u,c) in model) for u in range(len(nb))]
    assert all(len({w[u] for u in ne})>=min(3,len(ne)) for ne in nb)
    return T,M,''.join(map(str,w))

st=Counter()
orders=Counter()
sizes=Counter()
seen=set()
worst=purecase=unres=None
start=monotonic()
while st['geometries']<240 and monotonic()-start<180:
    m=3+st['geometries']%2
    g=make(m)
    if g is None:
        continue
    n,h,D,ks,F,walks,A,contacts,par=g
    key=n,ks,tuple(sorted(tuple(sorted(f)) for f in F))
    if key in seen:
        continue
    ck=base(n,ks,F,[(0,tri(0,k-1)[0]) for k in ks])
    if ck is None:
        continue
    _,_,nb,rim=ck
    U=set(range(n))
    if rim&U!=set(contacts):
        continue
    assert sum(len(s&U) for s in nb[:n])==2*n
    off=[n+sum(ks[:d]) for d in range(len(ks))]
    for j,u in enumerate(contacts):
        l=1+(j-1)%m
        r=1+j
        assert nb[u]=={par[u],off[l]+ks[l]-1,off[r]}
    seen.add(key)
    J=exact(n,ks,nb)
    ss,choices=tensor(ks)
    st.update(geometries=1,orbit_tuples=len(ss),joinable=J.bit_count())
    orders[n,m]+=1
    sizes[ks]+=1
    projs=[set() for _ in ks]
    for i,t in enumerate(ss):
        if J>>i&1:
            for d,pj in enumerate(projs):
                pj.add(t[:d]+t[d+1:])
    for i,t in enumerate(ss):
        if not (J>>i&1) and all(t[:d]+t[d+1:] in pj for d,pj in enumerate(projs)):
            st['bad_despite_every_codimension_one_projection_live']+=1
            if purecase is None:
                purecase=n,h,D,ks,walks,A,tuple(rows(k)[j] for k,j in zip(ks,t))
    box=False
    for options in product(*choices):
        mask=options[0][0]
        for z,f in options[1:]:
            mask &= z
        cnt=(J&mask).bit_count()
        den=mask.bit_count()
        assert den
        st['concrete_filling_tuples']+=1
        if not cnt:
            T,M,w=direct(n,ks,F,[f for z,f in options])
            print('EMPTY JOIN',n,'bounded faces',T,'center indices',M,
                  'independent unrestricted expanded witness',w,flush=True)
            assert w is None
            raise SystemExit
        box |= cnt==den
        if worst is None or cnt*worst[1]<worst[0]*den:
            worst=cnt,den,g,tuple(f for z,f in options)
    if box:
        st['arbitrary_fillings_box']+=1
    else:
        ids=[]
        num=0
        cnf=[]
        for k in ks:
            v=[num+i+1 for i in range(len(rows(k)))]
            num+=len(v)
            ids.append(v)
            cnf.extend([v[i] for i in a] for a in caps(k))
        cnf.extend([-v[j] for v,j in zip(ids,t)] for i,t in enumerate(ss) if J>>i&1)
        with Solver(name='g3',bootstrap_with=cnf) as S:
            if S.solve():
                st['still_unresolved']+=1
                if unres is None:
                    unres=n,h,D,ks,walks,A
            else:
                st['arbitrary_fillings_hitting_unsat']+=1
    if st['geometries']%60==0:
        print('completed',st['geometries'],flush=True)
print('counts by (order, outer degree-three leaf contacts)',dict(orders),'ring-size types',len(sizes))
print('exact results',dict(st),'first full-dimensional conflict',purecase,'first unresolved',unres)
if worst:
    cnt,den,g,fills=worst
    n,h,D,ks,F,walks,A,contacts,par=g
    T,M,w=direct(n,ks,F,fills)
    print('sparsest join',cnt,den,str(Fraction(cnt,den)),'n,h,D',n,h,D,'rim contacts',contacts,
          'bounded faces',T,'center indices',M,'expanded witness',w)
```
