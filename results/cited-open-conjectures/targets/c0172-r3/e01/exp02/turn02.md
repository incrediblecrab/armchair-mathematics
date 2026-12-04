```python
from itertools import product, permutations, combinations
from functools import lru_cache
import numpy as np

# Quadrilateral corners in order: inner_i, outer_i, outer_next, inner_next.
base = {
    "D02": [(0,1,2),(0,2,3)],
    "D13": [(0,1,3),(1,2,3)],
    "C": [(i,(i+1)%4,4) for i in range(4)],
    "O02": [(0,1,4),(0,4,3),(2,3,5),(2,5,1),(1,5,4),(3,4,5)]
}
base["O13"] = [tuple((v+1)%4 if v<4 else v for v in f) for f in base["O02"]]
def variants():
    for name,F in base.items():
        n = 1+max(map(max,F))
        tri = next(f for f in F if 1 in f and 2 in f)
        apex, = set(tri)-{1,2}
        rest = [f for f in F if f!=tri]
        yield name, F
        yield name+"-notch", rest
        yield name+"-ear", F+[(1,2,n)]
        for length in (2,3):
            path = [1]+list(range(n,n+length-1))+[2]
            yield name+"-fan"+str(length), rest+[(apex,u,v) for u,v in zip(path,path[1:])]

# Profile of one sector's contribution to its OUTER seam vertex:
# the radial neighbor is shared, all other neighbors are exclusive.
# 0 = already sees three; 1 = radial alone; 2 = extras but no new color;
# 3..5 = one extra vertex with a new color; 6..8 = two or more extras
# supplying just one new color. New colors are indexed skipping radial color.
P = 9
N = 3*4*P
def compatible(x,y):
    if x==0 or y==0: return True
    if x==1 or y==1: return (y if x==1 else x) in (1,3,4,5)
    return x>=3 and y>=3 and (x-3)%3 != (y-3)%3
J = np.array([[compatible(x,y) for y in range(P)] for x in range(P)])
D = np.array([[all(~J[y] | J[x]) for y in range(P)] for x in range(P)])
pop = np.array([m.bit_count() for m in range(16)])
lookup = np.zeros((4,3,16),dtype=int)
for a,e,m in product(range(4),range(3),range(16)):
    if not m&(1<<a): continue
    rest = m^(1<<a)
    if pop[m]>=3: t=0
    elif not rest: t=1 if e==0 else 2
    else:
        c = rest.bit_length()-1
        t = 3+(c-(c>a))+(3 if e>=2 else 0)
    lookup[a,e,m]=t

orders = []
for tail in permutations((1,2,3)):
    p = (0,)+tail
    def order(a):
        new = [c for c in range(4) if c!=a]
        ren = [p[c]-(p[c]>p[a]) for c in new]
        pro = [0,1,2]+[3+i for i in ren]+[6+i for i in ren]
        return [(p[a]-1)*4*P+p[b]*P+pro[t] for b in range(4) for t in range(P)]
    orders.append(np.ix_(order(1),order(2)))

def encode(T):
    return int.from_bytes(np.packbits(T,bitorder="little").tobytes(),"little")
def transfers(F):
    n = max(4,1+max(map(max,F)))
    adj = [set() for _ in range(n)]
    for u,v in [(0,1),(0,3),(2,3)]+[p for f in F for p in combinations(f,2)]:
        adj[u].add(v); adj[v].add(u)
    free = [i for i in range(n) if i not in (0,3)]
    A = np.empty((4**len(free),n),dtype=np.uint8)
    A[:,0], A[:,3] = 1,2
    A[:,free] = np.array(list(product(range(4),repeat=len(free))))
    B = np.left_shift(np.uint8(1),A)
    base_seen = np.column_stack([np.bitwise_or.reduce(B[:,list(nb)],axis=1) for nb in adj])
    fm = [np.bitwise_or.reduce(B[:,list(f)],axis=1) for f in F]
    for g in range(1<<len(F)):
        seen,ok = base_seen.copy(),np.ones(len(A),dtype=bool)
        deg = [len(nb) for nb in adj]
        for j,f in enumerate(F):
            if g>>j&1:
                ok &= pop[fm[j]]==3
                for v in f:
                    seen[:,v] |= 15^fm[j]
                    deg[v] += 1
        for v in range(4,n):
            ok &= pop[seen[:,v]]>=min(3,deg[v])
        profile = np.zeros((4,4,P,P),dtype=bool)
        left = lookup[1,min(2,deg[1]-1),seen[ok,1]]
        right = lookup[2,min(2,deg[2]-1),seen[ok,2]]
        profile[A[ok,1],A[ok,2],left,right] = True
        block = (J @ profile @ D).transpose(0,2,1,3).reshape(4*P,4*P)
        T = np.zeros((N,N),dtype=bool)
        for o in orders: T[o]=block
        yield g,encode(T)
def minimal(xs):
    ans = []
    for x in sorted(set(xs),key=int.bit_count):
        if not any((x&y)==y for y in ans): ans.append(x)
    return ans

names={}
total=0
for name,F in variants():
    for g,t in transfers(F):
        total+=1
        names.setdefault(t,(name,g))
hard = minimal(names)
print("alphabet, distinct, minimal:",total,len(names),len(hard),flush=True)
print("minimal letters:",[names[t] for t in hard],flush=True)

mask = (1<<N)-1
def rows(t):
    return tuple((t>>(N*i))&mask for i in range(N))
def transpose(t):
    a = np.unpackbits(np.frombuffer(t.to_bytes((N*N+7)//8,"little"),dtype=np.uint8),
                      bitorder="little",count=N*N).reshape(N,N)
    return encode(a.T)
R = list(map(rows,hard))
@lru_cache(maxsize=200000)
def move(j,x):
    r,y=R[j],0
    while x:
        b=x&-x; y|=r[b.bit_length()-1]; x^=b
    return y
def extend(t,j):
    return sum(move(j,x)<<(i*N) for i,x in enumerate(rows(t)))

# Exact all-word test for cycles of length 3,4,5,6 by two path products.
# Keep representatives so any failed diagonal identifies an actual graph.
def nextlayer(layer):
    result={}
    for t,w in layer.items():
        for j in range(len(hard)):
            y=extend(t,j)
            if y not in result: result[y]=w+(j,)
    ms=minimal(result)
    return {t:result[t] for t in ms}
one={t:(j,) for j,t in enumerate(hard)}
two=nextlayer(one)
print("minimal length-2 products:",len(two),flush=True)
def cycles(left,right,n):
    rt=[(transpose(t),w) for t,w in right.items()]
    for t,w in left.items():
        for u,v in rt:
            if not (t&u):
                print("ZERO diagonal, n =",n,[names[hard[j]] for j in w+v],flush=True)
                return False
    print("all cyclic words close, n =",n,flush=True)
    return True
cycles(one,two,3)
cycles(two,two,4)
if len(two)*len(hard)<=20000:
    three=nextlayer(two)
    print("minimal length-3 products:",len(three),flush=True)
    cycles(two,three,5)
    cycles(three,three,6)

# Stronger mixing test: does every nonempty first-letter row reach every
# nonempty last-letter column, regardless of the intervening letters?
front=minimal(x for rr in R for x in rr if x)
targets=minimal(x for t in hard for x in rows(transpose(t)) if x)
print("minimal nonempty rows/columns:",len(front),len(targets),flush=True)
for k in range(13):
    fails=sum(not(x&y) for x in front for y in targets)
    print("interior length, minimal reaches, disjoint pairs:",k,len(front),fails,flush=True)
    if not fails:
        print("all products of length",k+2,"are full rectangles on first domain and last image",flush=True)
        break
    nxt=minimal(move(j,x) for x in front for j in range(len(hard)))
    if nxt==[0] or set(nxt)==set(front):
        print("full-rectangle test blocked; zero reach:",nxt==[0],flush=True)
        break
    front=nxt
```
