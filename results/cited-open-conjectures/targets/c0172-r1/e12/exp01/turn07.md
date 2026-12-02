```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from fractions import Fraction
from time import monotonic
from pysat.solvers import Solver

# Let the core meet the outer rim in two separated contacts. Its inner
# side has one terminal ring; its outer side has two independently filled
# rings. Check all three terminal partitions jointly, not just pairwise.
rng = Random(140412)
C = range(4)

def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b

@lru_cache(None)
def rows(k):
    def go(w):
        if len(w)==k:
            if w[-1]!=0:
                yield w
        else:
            for c in range(min(4,max(w)+2)):
                if c!=w[-1]:
                    yield from go(w+(c,))
    return tuple(go((0,)))

@lru_cache(None)
def tri(a,b):
    if b-a<2:
        return ((),)
    return tuple(L+R+((a,i,b),) for i in range(a+1,b)
                 for L in tri(a,i) for R in tri(i,b))

@lru_cache(None)
def caps(k):
    fs = [(0,F) for F in tri(0,k-1)]
    fs.append((1,tuple((i,(i+1)%k,k) for i in range(k))))
    for a,b in combinations(range(k),2):
        F = [(i,(i+1)%k,k+int(not a<=i<b)) for i in range(k)]
        F += [(a,k,k+1),(b,k,k+1)]
        fs.append((2,tuple(F)))
    # Keep one smallest explicit representative per distinct row table.
    out = {}
    for m,F in fs:
        E = set(tuple(sorted(e)) for f in F for e in combinations(f,2))
        z = 0
        for i,w in enumerate(rows(k)):
            for extra in product(C,repeat=m):
                v = w+extra
                if all(v[a]!=v[b] for a,b in E):
                    z |= 1<<i
                    break
        assert z
        out.setdefault(z,(m,F))
    return out

def inspect(T,N):
    E = Counter()
    lk = [defaultdict(set) for _ in range(N)]
    if not T or len(set(tuple(sorted(f)) for f in T))!=len(T):
        return
    for f in T:
        if len(set(f))!=3:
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
    for (a,b),m in E.items():
        if m==1:
            rim[a].add(b)
            rim[b].add(a)
    if not conn(rim) or any(len(s)!=2 for s in rim.values()):
        return
    for u,g in enumerate(lk):
        d=[len(s) for s in g.values()]
        if not conn(g) or max(d)>2 or d.count(1)!=2*(u in rim):
            return
    return [set(g) for g in lk],rim

def make():
    n=rng.choice((8,9,10))
    h=rng.choice((3,4,4,5))
    W=[list(range(h)),[0]+list(range(h-1,0,-1))]
    deg=[2]*h
    dep=[0]*h
    for v in range(h,n):
        w=rng.choice(W)
        typ=rng.random()
        ix=list(range(len(w)))
        if typ<.48:
            mx=max(deg[u] for u in w)
            ix=[j for j in ix if deg[w[j]]==mx]
        elif typ<.63 and any(u>=h for u in w):
            ix=[j for j in ix if w[j]>=h]
        j=rng.choice(ix)
        u=w[j]
        deg[u]+=1
        deg.append(1)
        dep.append(dep[u]+1)
        w[j+1:j+1]=[v,u]
    D=sum(max(0,3-d) for d in deg)
    if D<n+2 or any(max(w)<h for w in W):
        return
    I,O=W
    t=rng.randrange(len(O))
    O=O[t:]+O[:t]
    j=rng.randrange(1,len(O))
    s=rng.randrange(min(3,j-1)+1)
    t=rng.randrange(min(3,len(O)-j-1)+1)
    path1,path2=O[:s+1],(O+[O[0]])[j:j+t+1]
    if len(set(path1+path2))!=len(path1)+len(path2):
        return
    X,Y=O[s:j+1],(O+[O[0]])[j+t:]
    ks=[]
    F=[]
    advances=[]
    for idx,w in enumerate((I,X,Y)):
        closed=idx==0
        A=[int((closed or 0<i<len(w)-1) and w[i-1]==w[(i+1)%len(w)])
           for i in range(len(w))]
        options=[k for k in (3,4,4,5,5,6) if k-(not closed)>=sum(A)]
        if not options:
            return
        k=rng.choice(options)
        off=n+sum(ks)
        for _ in range(k-(not closed)-sum(A)):
            A[rng.randrange(len(w))]+=1
        pos=0
        for i,u in enumerate(w):
            for _ in range(A[i]):
                F.append((u,off+pos%k,off+(pos+1)%k))
                pos+=1
            if closed or i+1<len(w):
                F.append((u,w[(i+1)%len(w)],off+pos%k))
        ks.append(k)
        advances.append(tuple(A))
    if len(rows(ks[0]))*len(rows(ks[1]))*len(rows(ks[2]))>500:
        return
    return n,h,D,max(dep),tuple(ks),tuple(F),tuple(deg),(I,X,Y),advances

def base(n,ks,F,fills):
    N=n+sum(ks)
    off=n
    T=list(F)
    for k,(m,ff) in zip(ks,fills):
        T.extend(tuple(off+t if t<k else N+t-k for t in f) for f in ff)
        N+=m
        off+=k
    ck=inspect(T,N)
    if ck is None:
        return
    nb,rim=ck
    M=[t for t,f in enumerate(T) if min(f)>=n]
    assert {v for t in M for v in T[t]}==set(range(n,N))
    return T,M,nb,rim

def x(v,c):
    return 1+4*v+c

def onehot(N):
    return [[x(v,c) for c in C] for v in range(N)]+[
        [-x(v,c),-x(v,d)] for v in range(N) for c,d in combinations(C,2)]

def selectors(cnf,off,k,start):
    ss=[]
    for j,w in enumerate(rows(k)):
        s=start+j
        ss.append(s)
        for a,b in combinations(range(k),2):
            for c in C:
                cnf.append([-s,-x(off+a,c),x(off+b,c) if w[a]==w[b] else -x(off+b,c)])
    return ss

def exact(n,ks,nb):
    p,q,r=ks
    cnf=onehot(len(nb))
    for ne in nb[:n]:
        for bad in combinations(C,min(3,len(ne))-1):
            cnf.append([x(v,c) for v in ne for c in C if c not in bad])
    bs=selectors(cnf,n+p,q,4*len(nb)+1)
    cs=selectors(cnf,n+p+q,r,4*len(nb)+1+len(bs))
    with Solver(name='g3',bootstrap_with=cnf) as S:
        J=[]
        for w in rows(p):
            a=[x(n+i,c) for i,c in enumerate(w)]
            J.append(tuple(sum(1<<j for j,c in enumerate(cs) if S.solve(assumptions=a+[b,c]))
                           for b in bs))
        return J

def direct(n,ks,F,fills):
    T,M,nb,rim=base(n,ks,F,fills)
    for t in M:
        z=len(nb)
        nb.append(set(T[t]))
        for v in T[t]:
            nb[v].add(z)
    # Independent unrestricted encoding: at degree >=3 all three 2+2
    # bipartitions of the four colors must have both parts represented.
    cnf=onehot(len(nb))
    for ne in nb:
        if len(ne)==2:
            a,b=ne
            cnf.extend([-x(a,c),-x(b,c)] for c in C)
        elif len(ne)>=3:
            for d in (1,2,3):
                cnf.extend([[x(v,c) for v in ne for c in colors]
                            for colors in ((0,d),tuple(c for c in C if c not in (0,d)))])
    with Solver(name='g4',bootstrap_with=cnf) as S:
        if not S.solve():
            return T,M,None
        model=set(S.get_model())
        w=[next(c for c in C if x(u,c) in model) for u in range(len(nb))]
    assert all(len({w[v] for v in ne})>=min(3,len(ne)) for ne in nb)
    return T,M,''.join(map(str,w))

st=Counter()
orders=Counter()
cycles=Counter()
sizes=Counter()
seen=set()
worst=pureexample=unresolved=None
t0=monotonic()
while st['geometries']<600 and monotonic()-t0<205:
    g=make()
    if g is None:
        continue
    n,h,D,depth,ks,F,deg,walks,adv=g
    key=n,ks,tuple(sorted(tuple(sorted(f)) for f in F))
    if key in seen:
        continue
    ck=base(n,ks,F,[(0,tri(0,k-1)[0]) for k in ks])
    if ck is None:
        continue
    T,M,nb,rim=ck
    U=set(range(n))
    if any(len(nb[u]&U)!=deg[u] for u in U):
        continue
    # The boundary cycle visits precisely two disjoint runs of core vertices.
    if sum(u in U and v not in U for u in rim for v in rim[u])!=4:
        continue
    seen.add(key)
    J=exact(n,ks,nb)
    nbrow=len(J[0])
    nc=len(rows(ks[2]))
    ac=[0]*len(J)
    bc=[0]*nbrow
    good=0
    for i,rr in enumerate(J):
        for j,z in enumerate(rr):
            ac[i] |= z
            bc[j] |= z
            good+=z.bit_count()
    pure=0
    for i,rr in enumerate(J):
        for j,z in enumerate(rr):
            if z:
                missing=ac[i]&bc[j]&~z
                pure+=missing.bit_count()
                if missing and pureexample is None:
                    k=next(bits(missing))
                    pureexample=(n,h,D,walks,adv,ks,tuple(rows(s)[t] for s,t in zip(ks,(i,j,k))))
    st.update(geometries=1,orbit_triples=len(J)*nbrow*nc,joinable=good,
              bad_with_all_three_pair_projections_live=pure,has_such_triple=int(pure>0),
              deeper_branch=int(depth>1))
    orders[n]+=1
    cycles[h]+=1
    sizes[ks]+=1
    A,B,H=(caps(k) for k in ks)
    rect=False
    for a in A:
        both=[(1<<nc)-1]*nbrow
        sums=[[0]*nc for _ in range(nbrow)]
        for i in bits(a):
            for j,z in enumerate(J[i]):
                both[j]&=z
                for c in bits(z):
                    sums[j][c]+=1
        for b in B:
            full=(1<<nc)-1
            freqs=[0]*nc
            for j in bits(b):
                full &= both[j]
                for c,v in enumerate(sums[j]):
                    freqs[c]+=v
            for d in H:
                if not(d&~full):
                    rect=True
                count=sum(freqs[c] for c in bits(d))
                den=a.bit_count()*b.bit_count()*d.bit_count()
                st['concrete_table_triples']+=1
                if not count:
                    T,M,w=direct(n,ks,F,(A[a],B[b],H[d]))
                    print('EMPTY JOIN',n,'bounded faces',T,'center indices',M,
                          'expanded unrestricted witness',w,flush=True)
                    assert w is None
                    raise SystemExit
                if worst is None or count*worst[1]<worst[0]*den:
                    worst=count,den,g,(A[a],B[b],H[d])
    if rect:
        st['arbitrary_fillings_box']+=1
    else:
        o=len(J)
        cnf=[[1+i for i in bits(a)] for a in A]
        cnf += [[1+o+j for j in bits(b)] for b in B]
        cnf += [[1+o+nbrow+c for c in bits(d)] for d in H]
        cnf += [[-1-i,-1-o-j,-1-o-nbrow-c] for i,rr in enumerate(J)
                for j,z in enumerate(rr) for c in bits(z)]
        with Solver(name='g3',bootstrap_with=cnf) as S:
            if S.solve():
                st['unresolved']+=1
                if unresolved is None:
                    unresolved=(n,h,D,walks,adv,ks,J)
            else:
                st['arbitrary_fillings_hitting_unsat']+=1
    if st['geometries']%200==0:
        print('completed',st['geometries'],flush=True)
print('orders',dict(orders),'cycle lengths',dict(cycles),'distinct ring-size triples',len(sizes))
print('exact three-ring results',dict(st),'first pairwise-but-not-jointly live',pureexample)
print('first unresolved arbitrary fillings',unresolved)
if worst:
    count,den,g,fills=worst
    n,h,D,depth,ks,F,deg,walks,adv=g
    T,M,w=direct(n,ks,F,fills)
    print('sparsest join',count,den,str(Fraction(count,den)),'core',n,'cycle',h,
          'deficit',D,'bounded faces',T,'center indices',M,'expanded witness',w)
```
