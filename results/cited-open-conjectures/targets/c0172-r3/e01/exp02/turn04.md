```python
from itertools import permutations, product, combinations
from functools import lru_cache
import time
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
base = {
    "D02":[(0,1,2),(0,2,3)], "D13":[(0,1,3),(1,2,3)],
    "C":[(i,(i+1)%4,4) for i in range(4)],
    "O02":[(0,1,4),(0,4,3),(2,3,5),(2,5,1),(1,5,4),(3,4,5)]
}
base["O13"]=[tuple((v+1)%4 if v<4 else v for v in f) for f in base["O02"]]
def variants():
    for name,F in base.items():
        n=1+max(map(max,F))
        tri=next(f for f in F if {1,2}<=set(f))
        p,=set(tri)-{1,2}
        rest=[f for f in F if f!=tri]
        yield name,F
        yield name+"-notch",rest
        yield name+"-ear",F+[(1,2,n)]
        for ell in (2,3):
            path=[1]+list(range(n,n+ell-1))+[2]
            yield name+"-fan"+str(ell),rest+[(p,u,v) for u,v in zip(path,path[1:])]
tiles=dict(variants())

# Independent graph-level verifier for any failed sufficient transfer test.
def solve(word,hg):
    n=len(word)
    E=set()
    def edge(u,v):
        assert u!=v
        E.add(tuple(sorted((u,v))))
    def triangle(f):
        for u,v in combinations(f,2): edge(u,v)
    k=1+2*n
    def guard(f):
        nonlocal k
        for u in f: edge(u,k)
        k+=1
    for i,(name,g) in enumerate(word):
        j=(i+1)%n
        a,b,c,d=1+i,1+n+i,1+n+j,1+j
        triangle((0,a,d));edge(a,b);edge(d,c)
        if hg>>i&1: guard((0,a,d))
        F=tiles[name]
        count=max(0,1+max(map(max,F))-4)
        lab=[a,b,c,d]+list(range(k,k+count));k+=count
        for z,f in enumerate(F):
            ff=tuple(lab[v] for v in f);triangle(ff)
            if g>>z&1: guard(ff)
    A=[[] for _ in range(k)]
    for u,v in E: A[u].append(v);A[v].append(u)
    V=lambda v,c:1+4*v+c
    with Solver(name="g3") as s:
        for v,nb in enumerate(A):
            s.add_clause([V(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):s.add_clause([-V(v,a),-V(v,b)])
            for forbidden in combinations(range(4),min(3,len(nb))-1):
                s.add_clause([V(u,c) for u in nb for c in range(4) if c not in forbidden])
        s.add_clause([V(0,0)])
        if not s.solve():return False
        pos=set(s.get_model())
        col=[next(c for c in range(4) if V(v,c) in pos) for v in range(k)]
        assert all(len({col[u] for u in nb})>=min(3,len(nb)) for nb in A)
        return True

def outer_ok(x,y):
    if 0 in (x,y): return True
    if 1 in (x,y): return (y if x==1 else x) in (1,3,4,5)
    return min(x,y)>=3 and (x-3)%3!=(y-3)%3
J0=np.array([[outer_ok(x,y) for y in range(9)] for x in range(9)])
D0=np.array([[np.all(~J0[y]|J0[x]) for y in range(9)] for x in range(9)])
pop=np.array([i.bit_count() for i in range(16)])
lookup=np.zeros((4,3,16),int)
for a,e,m in product(range(4),range(3),range(16)):
    if not (m>>a)&1: continue
    r=m^(1<<a)
    if pop[m]>=3:t=0
    elif not r:t=1 if e==0 else 2
    else:
        c=r.bit_length()-1
        t=3+c-int(c>a)+3*int(e>=2)
    lookup[a,e,m]=t

def profiles(F):
    n=max(4,1+max(map(max,F)))
    adj=[set() for _ in range(n)]
    for u,v in [(0,1),(0,3),(2,3)]+[p for f in F for p in combinations(f,2)]:
        adj[u].add(v);adj[v].add(u)
    free=[i for i in range(n) if i not in (0,3)]
    A=np.empty((4**len(free),n),dtype=np.uint8)
    A[:,0],A[:,3]=1,2
    A[:,free]=np.array(list(product(range(4),repeat=len(free))))
    B=np.left_shift(np.uint8(1),A)
    raw=np.column_stack([np.bitwise_or.reduce(B[:,list(nb)],axis=1) for nb in adj])
    fm=[np.bitwise_or.reduce(B[:,list(f)],axis=1) for f in F]
    for g in range(1<<len(F)):
        seen,ok=raw.copy(),np.ones(len(A),bool)
        deg=list(map(len,adj))
        for j,f in enumerate(F):
            if (g>>j)&1:
                ok &= pop[fm[j]]==3
                for v in f:
                    seen[:,v] |= 15^fm[j]
                    deg[v]+=1
        for v in range(4,n):
            ok &= pop[seen[:,v]]>=min(3,deg[v])
        l=lookup[1,min(2,deg[1]-1),seen[ok,1]]
        r=lookup[2,min(2,deg[2]-1),seen[ok,2]]
        il=((seen[ok,0]&10)==0).astype(int)
        ir=((seen[ok,3]&12)==0).astype(int)
        q=np.zeros((4,4,18,18),bool)
        q[A[ok,1],A[ok,2],2*l+il,2*r+ir]=True
        yield g,q

# Fix the hub to 0; require adjacent inner colors distinct and nonzero.
# Each seam now remembers the PREVIOUS inner color. Mark an actual turn
# (previous inner != next inner). A closed walk contains a turn iff the
# hub sees all three nonzero colors, with no privileged starting sector.
G=[(0,)+s for s in permutations((1,2,3))]
def inv(p):return tuple(p.index(i) for i in range(4))
def compose(p,q):return tuple(p[i] for i in q)
invindex=[G.index(inv(p)) for p in G]
shifts=[[G.index(compose(inv(p),q)) for q in G] for p in G]
K,N=72,432
width=N//8
mask=(1<<N)-1
# Each group frame maps labels (1,2,3) to (current, previous, remaining).
def order(a,p):
    rr=[p[c]-int(p[c]>p[a]) for c in range(4) if c!=a]
    o=[0,1,2]+[3+i for i in rr]+[6+i for i in rr]
    return np.array([(p[b]*9+o[q])*2+r for b,q,r in product(range(4),range(9),range(2))])
J=[np.array([[J0[x//2,y//2] and (turn or not(x%2 and y%2))
              for y in range(18)] for x in range(18)],bool) for turn in (0,1)]
D=np.array([[D0[x//2,y//2] and x%2<=y%2 for y in range(18)] for x in range(18)])
def pack(a):return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(t):
    return np.unpackbits(np.frombuffer(t.to_bytes(2*K*width,"little"),dtype=np.uint8),
                         bitorder="little").reshape(2,K,6,K)
@lru_cache(maxsize=4096)
def fromq(key):
    q=np.frombuffer(key,dtype=bool).reshape(4,4,18,18)
    T=np.zeros((2,K,N),bool)
    for turn,p in enumerate(((0,1,2,3),(0,1,3,2))):
        b=p[2]
        frame=(0,b,1,6-b-1)
        ix=np.ix_(order(1,p),K*G.index(frame)+order(2,compose(inv(frame),p)))
        block=(J[turn]@q@D).transpose(0,2,1,3).reshape(K,K)
        T[0][ix]=block
        if turn:T[1][ix]=block
    return pack(T)
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=int.bit_count):
        if not any(x&y==y for y in ans):ans.append(x)
    return ans
names={}
total=0
for name,F in tiles.items():
    for g,q in profiles(F):
        names.setdefault(fromq(q.tobytes()),(name,g));total+=1
hard=minimal(names)
print("alphabet, distinct, minimal marked transfers:",total,len(names),len(hard),flush=True)

def getrows(buf):
    return [int.from_bytes(buf[i:i+width],"little") for i in range(0,len(buf),width)]
R=[]
for t in hard:
    a=unpack(t);rr=[]
    for sh in shifts:
        x=getrows(np.packbits(np.take(a,sh,axis=2),bitorder="little").tobytes())
        rr.extend(u|(m<<N) for u,m in zip(x[:K],x[K:]))
    R.append(rr)
@lru_cache(maxsize=140000)
def move(j,x):
    r,y=R[j],0
    while x:
        b=x&-x;y|=r[b.bit_length()-1];x^=b
    return y
def extend(t,j):
    x=getrows(t.to_bytes(2*K*width,"little"))
    a,b=[],[]
    for u,m in zip(x[:K],x[K:]):
        z=move(j,u)
        a.append((z&mask).to_bytes(width,"little"))
        b.append(((z>>N)|(move(j,m)&mask)).to_bytes(width,"little"))
    return int.from_bytes(b"".join(a+b),"little")
def tr_swapped(t):
    a=np.take(unpack(t)[::-1],invindex,axis=2).transpose(0,3,2,1)
    return pack(a)

reps={t:(j,) for j,t in enumerate(hard)}
def products(front):
    result={}
    for t in front:
        for j in range(len(hard)):
            y=extend(t,j)
            if y not in result:result[y]=reps[t]+(j,)
    for y,w in result.items():reps.setdefault(y,w)
    return result
two=minimal(products(hard))
print("minimal two-letter prefixes:",len(two),flush=True)
pool=front=hard
sat_seen=set()
for depth in range(1,13):
    fail=0
    for t in front:
        tr=tr_swapped(t)
        for p in two:
            if not (p&tr):
                fail+=1
                if len(sat_seen)<6:
                    w=tuple(names[hard[j]] for j in reps[p]+reps[t])
                    if w not in sat_seen:
                        sat_seen.add(w)
                        if len(w)<=9:
                            bad=[hg for hg in range(1<<len(w)) if not solve(w,hg)]
                            print("failed restricted word:",w,"unrestricted UNSAT hub masks:",bad,flush=True)
                            if bad:raise SystemExit
    print("depth, pool, new, failed marked closures, seconds:",
          depth,len(pool),len(front),fail,round(time.monotonic()-start,1),flush=True)
    if fail or time.monotonic()-start>235:break
    ps=two if depth==1 else products(front)
    new=minimal(list(pool)+list(ps))
    front=list(set(new)-set(pool));pool=new
    if not front:
        print("ALL cyclic words at ALL lengths >=3 have a three-inner-color solution",
              "with no hub guards, extendible to any subset; final minima",len(pool),flush=True)
        break
```
