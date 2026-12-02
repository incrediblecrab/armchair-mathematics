```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Replace each simple terminal ring by two polygon blocks joined at a cut
# vertex or by a bridge. A bridge belongs to no centered face: do not
# silently require its two ends to have different colors.
rng = Random(140414)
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
                    if any(all(v[a]!=v[b] for a,b in E)
                           for v in (w+z for z in product(C,repeat=m))))
        assert ids
        ans.setdefault(ids,(m,F))
    return ans

def inspect(T,N):
    E = Counter()
    lk = [defaultdict(set) for _ in range(N)]
    if not T or len(set(tuple(sorted(f)) for f in T)) != len(T):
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

def cactus(off):
    p,q = (rng.choice((3,4,4,5)) for _ in range(2))
    A=tuple(range(off,off+p))
    off+=p
    a=rng.randrange(p)
    bridge=rng.randrange(2)
    if bridge:
        B=tuple(range(off,off+q))
        off+=q
        insert=list(B)+[B[0],A[a]]
        br=[(A[a],B[0])]
    else:
        B=(A[a],)+tuple(range(off,off+q-1))
        off+=q-1
        insert=list(B[1:])+[A[a]]
        br=[]
    W=list(A[:a+1])+insert+list(A[a+1:])
    # Cut the terminal boundary walk on a genuine polygon edge, not the bridge.
    edges={frozenset((u,Z[(j+1)%len(Z)])) for Z in (A,B) for j,u in enumerate(Z)}
    cut=rng.choice([j for j in range(len(W)) if frozenset((W[j-1],W[j])) in edges])
    return off,(A,B),W[cut:]+W[:cut],br

def make():
    n=rng.choice((8,9,10))
    h=rng.choice((3,4,4,5))
    W=[list(range(h)),[0]+list(range(h-1,0,-1))]
    deg=[2]*h
    for v in range(h,n):
        w=rng.choice(W)
        ix=list(range(len(w)))
        if rng.random()<.54:
            mx=max(deg[u] for u in w)
            ix=[j for j in ix if deg[w[j]]==mx]
        j=rng.choice(ix)
        u=w[j]
        deg[u]+=1
        deg.append(1)
        w[j+1:j+1]=[v,u]
    D=sum(max(0,3-d) for d in deg)
    if D<n+2 or any(max(w)<h for w in W):
        return
    I,O=W
    paths=[]
    for j in range(len(O)):
        vis={O[j]}
        for t in range(1,len(O)):
            v=O[(j+t)%len(O)]
            if v in vis:
                break
            vis.add(v)
            paths.append((j,t))
    j,t=rng.choice(paths)
    X=[O[(j+t+i)%len(O)] for i in range(len(O)-t+1)]
    N=n
    F=[]
    blocks=[]
    bridges=[]
    for d,w in enumerate((I,X)):
        N,Z,H,br=cactus(N)
        blocks.extend(Z)
        bridges.extend(br)
        A=[int((d==0 or 0<i<len(w)-1) and w[i-1]==w[(i+1)%len(w)])
           for i in range(len(w))]
        rem=len(H)-d-sum(A)
        if rem<0:
            return
        ix=list(range(len(w)))
        rng.shuffle(ix)
        for i in range(rem):
            A[ix[i] if i<len(ix) and rng.random()<.75 else rng.randrange(len(w))]+=1
        z=0
        for i,u in enumerate(w):
            for _ in range(A[i]):
                F.append((u,H[z%len(H)],H[(z+1)%len(H)]))
                z+=1
            if d==0 or i+1<len(w):
                F.append((u,w[(i+1)%len(w)],H[z%len(H)]))
        assert z==len(H)-d
    total=1
    for Z in blocks:
        total*=len(rows(len(Z)))
    if total>1000:
        return
    return n,h,D,N,tuple(F),tuple(blocks),tuple(bridges),deg

def base(n,N,F,blocks,fills):
    T=list(F)
    K=N
    for Z,(m,ff) in zip(blocks,fills):
        k=len(Z)
        T.extend(tuple(Z[t] if t<k else K+t-k for t in f) for f in ff)
        K+=m
    ck=inspect(T,K)
    if ck is None:
        return
    nb,rim=ck
    M=[j for j,f in enumerate(T) if min(f)>=n]
    assert {v for j in M for v in T[j]}==set(range(n,K))
    return T,M,nb,rim

def x(v,c):
    return 1+4*v+c

def onehot(N):
    return [[x(v,c) for c in C] for v in range(N)]+[
        [-x(v,c),-x(v,d)] for v in range(N) for c,d in combinations(C,2)]

@lru_cache(None)
def tensor(ks):
    ss=tuple(product(*(range(len(rows(k))) for k in ks)))
    sl=[[0]*len(rows(k)) for k in ks]
    for i,t in enumerate(ss):
        for d,j in enumerate(t):
            sl[d][j]|=1<<i
    choices=[[(sum(s[j] for j in ids),f) for ids,f in caps(k).items()] for s,k in zip(sl,ks)]
    boxes=[]
    for op in product(*choices):
        mask=op[0][0]
        for z,_ in op[1:]:
            mask &= z
        boxes.append((mask,mask.bit_count(),tuple(f for z,f in op)))
    return ss,boxes

def exact(n,N,nb,blocks,bridges):
    cnf=onehot(N)
    for ne in nb[:n]:
        for bad in combinations(C,min(3,len(ne))-1):
            cnf.append([x(v,c) for v in ne for c in C if c not in bad])
    gate=4*N+1
    for a,b in bridges:
        cnf.extend([-gate,-x(a,c),-x(b,c)] for c in C)
    sid=gate+1
    fixed=[]
    for d,Z in enumerate(blocks):
        sels=[]
        for w in rows(len(Z)):
            if not d:
                sels.append([x(v,c) for v,c in zip(Z,w)])
            else:
                s=sid
                sid+=1
                for a,b in combinations(range(len(Z)),2):
                    for c in C:
                        cnf.append([-s,-x(Z[a],c),x(Z[b],c) if w[a]==w[b] else -x(Z[b],c)])
                sels.append([s])
        fixed.append(sels)
    ss,_=tensor(tuple(map(len,blocks)))
    J=K=0
    with Solver(name='g3',bootstrap_with=cnf) as S:
        for i,t in enumerate(ss):
            a=[lit for d,j in enumerate(t) for lit in fixed[d][j]]
            if S.solve(assumptions=a+[gate]):
                J |= 1<<i
                K |= 1<<i
            elif bridges and S.solve(assumptions=a+[-gate]):
                J |= 1<<i
    return J,K

def direct(n,N,F,blocks,fills):
    T,M,nb,_=base(n,N,F,blocks,fills)
    for t in M:
        z=len(nb)
        nb.append(set(T[t]))
        for v in T[t]:
            nb[v].add(z)
    cnf=onehot(len(nb))
    for ne in nb:
        if len(ne)==2:
            a,b=ne
            cnf.extend([-x(a,c),-x(b,c)] for c in C)
        elif len(ne)>=3:
            for d in (1,2,3):
                for pair in ((0,d),tuple(c for c in C if c not in (0,d))):
                    cnf.append([x(v,c) for v in ne for c in pair])
    with Solver(name='g4',bootstrap_with=cnf) as S:
        if not S.solve():
            return T,M,None
        model=set(S.get_model())
        w=[next(c for c in C if x(u,c) in model) for u in range(len(nb))]
    assert all(len({w[v] for v in ne})>=min(3,len(ne)) for ne in nb)
    return T,M,''.join(map(str,w))

st=Counter()
orders=Counter()
kinds=Counter()
seen=set()
worst=firstmono=unresolved=None
start=monotonic()
while st['geometries']<450 and monotonic()-start<180:
    g=make()
    if g is None:
        continue
    n,h,D,N,F,blocks,bridges,deg=g
    key=n,blocks,tuple(sorted(tuple(sorted(f)) for f in F))
    if key in seen:
        continue
    ks=tuple(map(len,blocks))
    ck=base(n,N,F,blocks,[(0,tri(0,k-1)[0]) for k in ks])
    if ck is None:
        continue
    _,M,nb,rim=ck
    U=set(range(n))
    if not rim&U or any(len(nb[u]&U)!=deg[u] for u in U):
        continue
    assert all(b in nb[a] for a,b in bridges)
    seen.add(key)
    ss,boxes=tensor(ks)
    J,K=exact(n,N,nb,blocks,bridges)
    mono=(J&~K).bit_count()
    st.update(geometries=1,orbit_tuples=len(ss),joinable=J.bit_count(),
              require_monochromatic_bridge=mono,records_with_such_rows=int(mono>0))
    if mono and firstmono is None:
        t=ss[((J&~K)&-(J&~K)).bit_length()-1]
        firstmono=n,h,D,F,blocks,bridges,tuple(rows(k)[j] for k,j in zip(ks,t))
    orders[n]+=1
    kinds[len(bridges)]+=1
    box=False
    for mask,den,ff in boxes:
        cnt=(J&mask).bit_count()
        st['concrete_filling_tuples']+=1
        if not cnt:
            T,M,w=direct(n,N,F,blocks,ff)
            print('EMPTY JOIN',n,'bounded faces',T,'center indices',M,
                  'independent expanded unrestricted witness',w,flush=True)
            assert w is None
            raise SystemExit
        if not(K&mask):
            st['concrete_assemblies_forcing_monochromatic_bridge']+=1
        box |= cnt==den
        if worst is None or cnt*worst[1]<worst[0]*den:
            worst=cnt,den,g,ff
    if box:
        st['arbitrary_block_fillings_box']+=1
    else:
        num=0
        ids=[]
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
                if unresolved is None:
                    unresolved=n,h,D,F,blocks,bridges,hex(J)
            else:
                st['arbitrary_block_fillings_hitting_unsat']+=1
    if st['geometries']%150==0:
        print('completed',st['geometries'],flush=True)
print('orders',dict(orders),'by number of bridges between blocks',dict(kinds),'counts',dict(st))
print('first bridge-dependent row tuple',firstmono,'first arbitrary-filling exception',unresolved)
if worst:
    cnt,den,g,ff=worst
    n,h,D,N,F,blocks,bridges,deg=g
    T,M,w=direct(n,N,F,blocks,ff)
    print('sparsest join',cnt,den,str(Fraction(cnt,den)),'core',n,'cycle',h,'deficit',D,
          'blocks',blocks,'bridges',bridges,'bounded faces',T,'center indices',M,'expanded witness',w)
```
