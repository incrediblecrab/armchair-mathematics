```python
from functools import cache, reduce
from itertools import product, combinations
from operator import or_
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def edge(i,j):
    i,j = sorted((i,j))
    return 1 << (j*(j-1)//2+i)

@cache
def relabel(g,L):
    return sum(edge(L[i],L[j]) for j in range(len(L)) for i in range(j) if g & edge(i,j))

@cache
def disks(b,t):
    if b==2:
        return (1,) if not t else ()
    root = edge(0,b-1)
    out = [g|root for g in disks(b+1,t-1) if not g&root] if t else []
    for k in range(1,b-1):
        for u in range(t+1):
            L = tuple(range(k+1))+tuple(range(b,b+u))
            R = tuple(range(k,b))+tuple(range(b+u,b+t))
            A = [relabel(g,L) for g in disks(k+1,u)]
            B = [relabel(g,R) for g in disks(b-k,t-u)]
            out.extend(x|y|root for x in A for y in B)
    return tuple(out)

# c=0; the middle colors, cyclically, are 1,2,3. Endpoints are unrestricted.
# At each seam, the middle already sees 0,end; the end already sees mid.
# For a site needing two more colors retain 0, each singleton, or ">=2".
def code(z,order):
    if not z: return 0
    if z.bit_count()>1: return 4
    return 1+order.index(z.bit_length()-1)

def lookup(mid,e):
    frame = (0,mid,1+mid%3,1+(mid+1)%3)
    end = frame[e]
    T = np.empty((16,16),dtype=np.uint16)
    for M,E in product(range(16),repeat=2):
        m = M & ~(1 | (1<<end))
        a = int(bool(m)) if e else code(m,frame[1:])
        b = code(E & ~(1<<mid),[frame[i] for i in (0,2,3)])
        T[M,E] = 5*a+b
    return T,end

def weak(x):
    return range(5) if x==4 else (0,x) if x else (0,)
def downstate(x):
    m,e = divmod(x,5)
    return [5*a+b for a,b in product(weak(m),weak(e))]
def size(e):
    return 10 if e else 25

@cache
def down(nl,nr):
    return [sum(1<<(nr*a+b) for a,b in product(downstate(i),downstate(j)))
            for i,j in product(range(nl),range(nr))]
@cache
def closed(nl,nr,vals):
    D = down(nl,nr)
    return reduce(or_,(D[v] for v in np.frombuffer(vals,dtype=np.uint16)),0)

patterns = list(product(range(4),repeat=2))
shifts = {}
offset = 0
for e,f in patterns:
    shifts[e,f] = offset
    offset += size(e)*size(f)
pop = np.array([s.bit_count() for s in range(16)],dtype=np.uint8)
groups = {}
freq = Counter()
for b,t in product((5,6,7),range(4)):
    G = np.array(disks(b,t),dtype=np.int64)
    n = b+t
    N = np.zeros((len(G),n),dtype=np.int16)
    for j in range(n):
        for i in range(j):
            a = ((G >> (j*(j-1)//2+i)) & 1).astype(np.int16)
            N[:,i] |= a<<j
            N[:,j] |= a<<i
    off = list(range(3,b-2))+list(range(b,n))
    D = np.array(list(product(range(4),repeat=len(off))),dtype=np.uint8)
    req = np.array([min(3,i.bit_count()) for i in range(1<<n)],dtype=np.uint8)
    S = [0]*len(G)
    for e,f in patterns:
        TL,el = lookup(1,e)
        TR,er = lookup(2,f)
        nl,nr = size(e),size(f)
        X = np.zeros((n,len(D)),dtype=np.uint8)
        X[[0,1,2,b-2,b-1]] = np.array([0,1,el,er,2],dtype=np.uint8)[:,None]
        if off: X[off] = D.T
        bit = np.uint8(1)<<X
        seen = np.zeros((1<<n,len(D)),dtype=np.uint8)
        for i in range(n): seen[1<<i:2<<i] = seen[:1<<i] | bit[i]
        passed = pop[seen] >= req[:,None]
        for lo in range(0,len(G),64):
            A = N[lo:lo+64]
            L = TL[seen[A[:,1]],seen[A[:,2]]]
            R = TR[seen[A[:,b-1]],seen[A[:,b-2]]]
            V = nr*L+R
            ok = np.ones(V.shape,dtype=bool)
            for v in off: ok &= passed[A[:,v]]
            for j,(row,valid) in enumerate(zip(V,ok),lo):
                S[j] |= closed(nl,nr,np.unique(row[valid]).tobytes()) << shifts[e,f]
    for g,s in zip(G.tolist(),S):
        F = (int(bool(g&edge(0,2))),int(bool(g&edge(0,b-2))))
        groups.setdefault((F,s),(b,t,g))
        freq[F,s] += 1

mins = []
for F in product(range(2),repeat=2):
    K = sorted((s for f,s in groups if f==F),key=int.bit_count)
    keep = []
    for s in K:
        if not any((k&s)==k for k in keep): keep.append(s)
    mins.extend((F,s,groups[F,s]) for s in keep)
    print("chords",F,"distinct/minimal",len(K),len(keep),"empty sectors",freq[F,0])
print("total sectors",sum(freq.values()),flush=True)

starts = (0,25,35,45)
def unite(x,y):
    return x==4 or y==4 or (x!=0 and y!=0 and x!=y)
H = np.zeros((55,55),dtype=np.float32)
for e in range(4):
    for x,y in product(range(size(e)),repeat=2):
        a,b = divmod(x,5)
        c,d = divmod(y,5)
        H[starts[e]+x,starts[e]+y] = (bool(a or c) if e else unite(a,c)) and unite(b,d)

def transfer(s):
    R = np.zeros_like(H)
    for e,f in patterns:
        nl,nr = size(e),size(f)
        z = (s>>shifts[e,f])&((1<<(nl*nr))-1)
        v = np.unpackbits(np.frombuffer(z.to_bytes((nl*nr+7)//8,"little"),dtype=np.uint8),
                          bitorder="little")[:nl*nr]
        R[starts[e]:starts[e]+nl,starts[f]:starts[f]+nr] = v.reshape(nl,nr)
    return ((R@H)>0).astype(np.float32)
def packed(a):
    return int.from_bytes(np.packbits(a.ravel(),bitorder="little").tobytes(),"little")

mins.sort(key=lambda z:z[1].bit_count())
test = mins[:180]
T = [transfer(s) for _,s,_ in test]
Z = [packed(a>0) for a in T]
good = {(i,j):not (r[0][1] and u[0][0]) for i,r in enumerate(test) for j,u in enumerate(test)}
total = bad = 0
fail = []
for i in range(len(T)):
    for j in range(len(T)):
        if not good[i,j]: continue
        close = packed((T[i]@T[j]).T>0)
        for k,z in enumerate(Z):
            if not (good[j,k] and good[k,i]): continue
            total += 1
            if not close&z:
                bad += 1
                if len(fail)<6: fail.append(tuple(test[a][2] for a in (i,j,k)))
print("minimal sectors tested/total",len(test),len(mins),"simple ordered triples",total,
      "no distinct-nonzero-middle witness",bad,flush=True)

def direct(word):
    cursor = 7
    edges = set()
    for i,(b,t,g) in enumerate(word):
        j = (i+1)%3
        L = [0,1+2*i,2+2*i]+list(range(cursor,cursor+b-5))+[2+2*j,1+2*j]
        cursor += b-5
        L.extend(range(cursor,cursor+t))
        cursor += t
        edges.update(tuple(sorted((L[v],L[w]))) for w in range(b+t)
                     for v in range(w) if g&edge(v,w))
    N = [sorted(y if x==v else x for x,y in edges if v in (x,y)) for v in range(cursor)]
    assert len(edges)==3*cursor-3-sum(b-4 for b,t,g in word)
    var = lambda v,a: 1+4*v+a
    with Solver(name="g3") as sol:
        for v,A in enumerate(N):
            sol.add_clause([var(v,a) for a in range(4)])
            for a,b in combinations(range(4),2): sol.add_clause([-var(v,a),-var(v,b)])
            for pal in combinations(range(4),min(3,len(A))-1):
                sol.add_clause([var(w,a) for w in A for a in range(4) if a not in pal])
        sol.add_clause([var(0,0)])
        def solve(assumptions):
            if not sol.solve(assumptions=assumptions): return None
            p = set(sol.get_model())
            ans = [next(a for a in range(4) if var(v,a) in p) for v in range(cursor)]
            assert all(len({ans[w] for w in A})>=min(3,len(A)) for A in N)
            return ''.join(map(str,ans))
        return solve([var(1,1),var(3,2),var(5,3)]),solve([])
for w in fail:
    print("word",w,"direct restricted/unrestricted:",direct(w))
```


