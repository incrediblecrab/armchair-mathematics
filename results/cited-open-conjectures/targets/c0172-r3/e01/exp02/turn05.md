```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def minimal(xs):
    ans = []
    for x in sorted(set(xs), key=int.bit_count):
        if not any((x & y) == y for y in ans):
            ans.append(x)
    return ans

# Close the fan-path language first. Normalize the fan apex to 0.
# A row fixes the first oriented path edge's two colors; a column records
# the most recent oriented edge and the colors seen so far by the apex.
M = [m for m in range(16) if m.bit_count() < 3 or m == 15]
L, W = len(M), 16*len(M)
rowmask = (1 << W)-1
def saturated(m):
    return 15 if m.bit_count() >= 3 else m
def lower(m):
    return sum(1 << i for i,t in enumerate(M) if (saturated(m) & t) == t)
def valid(h,u,v):
    return not h or (u and v and u != v)
def first(h):
    rows = []
    for u,v in product(range(4),repeat=2):
        k = 4*u+v
        m = 15 if h else (1<<u)|(1<<v)
        rows.append((lower(m) << (L*k)) if valid(h,u,v) else 0)
    return sum(x << (W*i) for i,x in enumerate(rows))
step = {}
for h,g in product(range(2),repeat=2):
    a = []
    for x,y,m in product(range(4),range(4),M):
        zset = 0
        for z in range(4):
            if not valid(g,y,z): continue
            # At the retiring path vertex, a neighboring guard suffices.
            # Otherwise its three neighbors are precisely apex, x, z.
            if not (h or g or (x and z and x != z)): continue
            zset |= lower(15 if g else m|(1<<z)) << (L*(4*y+z))
        a.append(zset)
    step[h,g] = a

@lru_cache(maxsize=60000)
def pathmove(h,g,x):
    r,y = step[h,g],0
    while x:
        b=x&-x; y|=r[b.bit_length()-1]; x^=b
    return y
def advance(t,h,g):
    return sum(pathmove(h,g,(t>>(i*W))&rowmask) << (i*W) for i in range(16))

# Keep the endpoint guard flags fixed: these determine the degrees and
# the guard-color contributions at the outer seam vertices.
pool = {(f,h):{advance(first(f),f,h):(f,h)}
        for f,h in product(range(2),repeat=2)}
front = pool
while any(front.values()):
    tmp = {k:dict(v) for k,v in pool.items()}
    for (f,h),D in front.items():
        for t,w in D.items():
            for g in range(2):
                tmp[f,g].setdefault(advance(t,h,g),w+(g,))
    new = {k:{t:D[t] for t in minimal(D)} for k,D in tmp.items()}
    front = {k:{t:w for t,w in new[k].items() if t not in pool[k]} for k in new}
    pool = new
paths = [(t,w) for D in pool.values() for t,w in D.items()]
print("ALL fan lengths >=2, final path minima by endpoint flags:",
      {k:len(D) for k,D in pool.items()},flush=True)
print("representative length histogram:",dict(sorted(Counter(len(w) for _,w in paths).items())),flush=True)

base = {
    "D02":[(0,1,2),(0,2,3)], "D13":[(0,1,3),(1,2,3)],
    "C":[(i,(i+1)%4,4) for i in range(4)],
    "O02":[(0,1,4),(0,4,3),(2,3,5),(2,5,1),(1,5,4),(3,4,5)]
}
base["O13"] = [tuple((v+1)%4 if v<4 else v for v in f) for f in base["O02"]]
pop = np.array([m.bit_count() for m in range(16)])
lookup = np.zeros((4,3,16),int)
for a,e,m in product(range(4),range(3),range(16)):
    if not (m>>a)&1: continue
    r=m^(1<<a)
    if pop[m]>=3: t=0
    elif not r: t=1 if e==0 else 2
    else:
        c=r.bit_length()-1
        t=3+c-int(c>a)+3*int(e>=2)
    lookup[a,e,m]=t

@lru_cache(None)
def pathoptions(t,w):
    # For given (apex, left end, right end), return the two ends' extra
    # color masks and the apex mask. Only maximal apex reports are needed.
    out = {}
    for a in range(4):
        p = list(range(4))
        p[0],p[a]=p[a],p[0]
        pm = [sum(1<<p[c] for c in range(4) if (m>>c)&1) for m in range(16)]
        for u,v in product(range(4),repeat=2):
            opts = set()
            for b,c in product(range(4),repeat=2):
                masks=(t>>(W*(4*u+b)+L*(4*c+v)))&((1<<L)-1)
                good=[m for i,m in enumerate(M) if (masks>>i)&1]
                for m in good:
                    if any(s!=m and (s&m)==m for s in good): continue
                    l=(1<<b)|((15^(1|(1<<u)|(1<<b))) if w[0] else 0)
                    r=(1<<c)|((15^(1|(1<<v)|(1<<c))) if w[-1] else 0)
                    opts.add((pm[l],pm[r],pm[m]))
            out[a,p[u],p[v]]=sorted(opts)
    return out

def profiles(F,fan=None):
    n=max(4,1+max(map(max,F)))
    adj=[set() for _ in range(n)]
    edges=[(0,1),(0,3),(2,3)]+[p for f in F for p in combinations(f,2)]
    if fan:
        apex,t,w=fan
        edges.extend([(apex,1),(apex,2)])
    for u,v in edges: adj[u].add(v); adj[v].add(u)
    free=[i for i in range(n) if i not in (0,3)]
    A=np.empty((4**len(free),n),dtype=np.uint8)
    A[:,0],A[:,3]=1,2
    A[:,free]=np.array(list(product(range(4),repeat=len(free))))
    B=np.left_shift(np.uint8(1),A)
    raw=np.column_stack([np.bitwise_or.reduce(B[:,list(nb)],axis=1) for nb in adj])
    fm=[np.bitwise_or.reduce(B[:,list(f)],axis=1) for f in F]
    original_deg=list(map(len,adj))
    if fan:
        opts=pathoptions(t,w)
        events=np.array([(i,l,r,m) for i,row in enumerate(A)
                         for l,r,m in opts[row[apex],row[1],row[2]]],dtype=int).reshape(-1,4)
        ids=events[:,0]
        A,raw=A[ids],raw[ids]
        fm=[x[ids] for x in fm]
        for j,col in ((1,1),(2,2),(apex,3)):
            raw[:,j] |= events[:,col].astype(np.uint8)
        original_deg[1]+=1+w[0];original_deg[2]+=1+w[-1]
        original_deg[apex]+=len(w)-1+sum(w)
    for g in range(1<<len(F)):
        seen,ok=raw.copy(),np.ones(len(A),bool)
        deg=original_deg.copy()
        for j,f in enumerate(F):
            if (g>>j)&1:
                ok &= pop[fm[j]]==3
                for v in f:
                    seen[:,v] |= 15^fm[j]; deg[v]+=1
        for v in range(4,n):
            ok &= pop[seen[:,v]]>=min(3,deg[v])
        l=lookup[1,min(2,deg[1]-1),seen[ok,1]]
        r=lookup[2,min(2,deg[2]-1),seen[ok,2]]
        il=((seen[ok,0]&10)==0).astype(int)
        ir=((seen[ok,3]&12)==0).astype(int)
        q=np.zeros((4,4,18,18),bool)
        q[A[ok,1],A[ok,2],2*l+il,2*r+ir]=True
        yield g,q

def outer_ok(x,y):
    if 0 in (x,y): return True
    if 1 in (x,y): return (y if x==1 else x) in (1,3,4,5)
    return min(x,y)>=3 and (x-3)%3!=(y-3)%3
J0=np.array([[outer_ok(x,y) for y in range(9)] for x in range(9)])
D0=np.array([[np.all(~J0[y]|J0[x]) for y in range(9)] for x in range(9)])
J=[np.array([[J0[x//2,y//2] and (turn or not(x%2 and y%2))
              for y in range(18)] for x in range(18)],bool) for turn in (0,1)]
D=np.array([[D0[x//2,y//2] and x%2<=y%2 for y in range(18)] for x in range(18)])
G=[(0,)+s for s in permutations((1,2,3))]
def inv(p): return tuple(p.index(i) for i in range(4))
def compose(p,q): return tuple(p[i] for i in q)
invindex=[G.index(inv(p)) for p in G]
shifts=[[G.index(compose(inv(p),q)) for q in G] for p in G]
K,N=72,432
width=N//8
mask=(1<<N)-1
def order(a,p):
    rr=[p[c]-int(p[c]>p[a]) for c in range(4) if c!=a]
    o=[0,1,2]+[3+i for i in rr]+[6+i for i in rr]
    return np.array([(p[b]*9+o[q])*2+r for b,q,r in product(range(4),range(9),range(2))])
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
        frame=(0,b,1,5-b)
        ix=np.ix_(order(1,p),K*G.index(frame)+order(2,compose(inv(frame),p)))
        block=(J[turn]@q@D).transpose(0,2,1,3).reshape(K,K)
        T[0][ix]=block
        if turn:T[1][ix]=block
    return pack(T)

names={}
num=0
for name,F in base.items():
    n=1+max(map(max,F))
    tri=next(f for f in F if {1,2}<=set(f))
    apex,=set(tri)-{1,2}
    rest=[f for f in F if f!=tri]
    for typ,faces,fan in ([("plain",F,None),("notch",rest,None),("ear",F+[(1,2,n)],None)]
                          +[("fan",rest,(apex,t,w)) for t,w in paths]):
        for g,q in profiles(faces,fan):
            names.setdefault(fromq(q.tobytes()),(name,typ,g,fan[2] if fan else ()))
            num+=1
hard=minimal(names)
print("finite sector representatives, distinct marked relations, minima:",num,len(names),len(hard),flush=True)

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
    return pack(np.take(unpack(t)[::-1],invindex,axis=2).transpose(0,3,2,1))

def direct(word,hg):
    from pysat.solvers import Solver
    n=len(word); k=1+2*n; E=set()
    def edge(a,b):
        assert a!=b
        E.add(tuple(sorted((a,b))))
    def triangle(f):
        for a,b in combinations(f,2):edge(a,b)
    def guard(f):
        nonlocal k
        for v in f:edge(v,k)
        k+=1
    for i,(name,typ,g,w) in enumerate(word):
        j=(i+1)%n; a,b,c,d=1+i,1+n+i,1+n+j,1+j
        triangle((0,a,d));edge(a,b);edge(d,c)
        if hg>>i&1:guard((0,a,d))
        F=base[name];s=1+max(map(max,F))
        tri=next(f for f in F if {1,2}<=set(f));p,=set(tri)-{1,2}
        if typ in ("fan","notch"):F=[f for f in F if f!=tri]
        if typ=="ear":F=F+[(1,2,s)];s+=1
        if typ=="fan":
            path=[1]+list(range(s,s+len(w)-1))+[2]
            g|=sum(h<<(len(F)+q) for q,h in enumerate(w))
            F=F+[(p,u,v) for u,v in zip(path,path[1:])];s+=len(w)-1
        lab=[a,b,c,d]+list(range(k,k+s-4));k+=s-4
        for q,f in enumerate(F):
            ff=tuple(lab[v] for v in f); triangle(ff)
            if (g>>q)&1:guard(ff)
    A=[[] for _ in range(k)]
    for u,v in E:A[u].append(v);A[v].append(u)
    V=lambda v,c:1+4*v+c
    with Solver(name="g3") as sol:
        for v,nb in enumerate(A):
            sol.add_clause([V(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):sol.add_clause([-V(v,a),-V(v,b)])
            for S in combinations(range(4),min(3,len(nb))-1):
                sol.add_clause([V(u,c) for u in nb for c in range(4) if c not in S])
        sol.add_clause([V(0,0)])
        if not sol.solve():
            print("UNRESTRICTED UNSAT: vertices, edges, hub guard mask",k,sorted(E),hg,flush=True)
            return False
        pos=set(sol.get_model())
        col=[next(c for c in range(4) if V(v,c) in pos) for v in range(k)]
        assert all(len({col[u] for u in nb})>=min(3,len(nb)) for nb in A)
        return True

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
depth=0
while front:
    depth+=1
    tr=[(t,tr_swapped(t)) for t in front]
    failures=[(p,t) for t,u in tr for p in two if not p&u]
    print("depth, pool, new, failed marked closures:",depth,len(pool),len(front),len(failures),flush=True)
    if failures:
        for p,t in failures[:12]:
            word=[names[hard[j]] for j in reps[p]+reps[t]]
            print("restricted failure:",word,flush=True)
            if not all(direct(word,hg) for hg in range(1<<len(word))):raise SystemExit
        print("checked unrestricted hub masks on first",min(12,len(failures)),"failures; all SAT",flush=True)
        break
    ps=two if depth==1 else products(front)
    new=minimal(list(pool)+list(ps))
    front=list(set(new)-set(pool));pool=new
else:
    print("CERTIFIED: arbitrary fan lengths and guard words, arbitrary mixed sectors and hub guards,"
          " all circumferences >=3; final marked semigroup minima",len(pool),flush=True)
```
