```python
import ctypes as C
import ctypes.util
import itertools as it
import math
import time
from collections import Counter
from functools import reduce, cache

import numpy as np
import sympy as sp

start = time.monotonic()

def hive(n):
    v = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    ix = {p:k for k,p in enumerate(v)}
    rows, tags = [], []
    for i in range(n-1):
        for j in range(n-1-i):
            a,b,c = (i,j),(i+1,j),(i,j+1)
            d,e,f = (i+1,j+1),(i+2,j),(i,j+2)
            for k,(o,p,q,r) in enumerate(((b,c,a,d),(b,d,c,e),(c,d,b,f))):
                row = [0]*len(v)
                for t,s in ((o,1),(p,1),(q,-1),(r,-1)):
                    row[ix[t]] += s
                rows.append(row)
                tags.append((i,j,k))
    return v,np.array(rows,dtype=int),tags,[k for k,(i,j) in enumerate(v) if i*j and i+j<n]

v,F,t4,I = hive(4)
v8,F8,t8,I8 = hive(8)
A = F[:,I]
T = np.zeros((len(v8),len(v)),dtype=int)
for k,(i,j) in enumerate(v8):
    a,b = i//2,j//2
    pts = ((a+1,b),(a,b+1)) if i%2 and j%2 else ((a,b),(a+i%2,b+j%2))
    for p in pts:
        T[k,v.index(p)] += 1
ixF = {tuple(r):k for k,r in enumerate(F)}
lift = [ixF[tuple(r)] if r.any() else -1 for r in F8@T]
forced = [t for t,(i,j,k) in enumerate(t8)
          if (j==0 and i%2==0 and k in (0,1))
          or (i==0 and j%2==0 and k in (0,2))
          or (i+j==6 and j%2==0 and k in (1,2))]
assert all(lift[t]==-1 for t in forced)
K = sp.Matrix.hstack(*sp.Matrix(F8[np.ix_(forced,I8)]).nullspace())
assert all(x.is_Integer for x in K)
assert set(map(tuple,sp.eye(K.cols).tolist())) <= set(map(tuple,K.tolist()))
B = F8[:,I8]@np.array(K,dtype=int)

# Integral conformally indecomposable base moves, as in turn 1.
rmax = 0
for r,t in it.combinations(A,2):
    z = np.cross(r,t)
    g = math.gcd(*map(int,z))
    if g:
        rmax = max(rmax,int(max(abs(z//g))))
radius = 3*rmax
pts = np.array(list(it.product(range(-radius,radius+1),repeat=3)))
Y = pts@A.T
G, ag = [], np.empty((0,len(F)),dtype=int)
for k in np.argsort(abs(Y).sum(axis=1),kind="stable"):
    y = Y[k]
    if y.any() and not np.any(np.all((ag>=np.minimum(0,y))&(ag<=np.maximum(0,y)),axis=1)):
        G.append(tuple(map(int,pts[k])))
        ag = np.vstack((ag,y))
w = 3*int(abs(ag).max())
n = len(F)
@cache
def need(p):
    u = np.maximum(0,-(A@p))
    assert max(u)<=w
    return sum(((1<<int(x))-1)<<(i*w) for i,x in enumerate(u))
@cache
def nbr(p):
    return [tuple(x+y for x,y in zip(p,g)) for g in G]

def antichain(xs):
    ans = []
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((a&x)==a for a in ans):
            ans.append(x)
    return ans

state = {((0,0,0),):0}
R = {}
for k in (2,3,4):
    masks,new = set(),{}
    for ps,m in state.items():
        for p in ps:
            for q in nbr(p):
                if q not in ps:
                    mm = m|need(q)
                    masks.add(mm)
                    if k<4:
                        new[tuple(sorted((*ps,q)))]=mm
    R[k] = [tuple((m>>(i*w)&((1<<w)-1)).bit_count() for i in range(n))
            for m in antichain(masks)]
    state = new
assert (len(G),len(R[3]),len(R[4]))==(26,75,220)
def primitive(vv):
    d = reduce(sp.ilcm,(sp.denom(x) for x in vv),1)
    u = tuple(int(d*x) for x in vv)
    g = math.gcd(*u)
    return tuple(x//g for x in u)
def supp(r):
    return sum(1<<i for i,x in enumerate(r) if x)
eq = [primitive(r) for r in sp.Matrix(F).T.nullspace()]
rays = list(map(tuple,np.eye(n,dtype=int).tolist()))
for e in eq:
    plus,minus,zero = [],[],set()
    for r in rays:
        d=sum(x*y for x,y in zip(e,r))
        if d:
            (plus if d>0 else minus).append((abs(d),r))
        else:
            zero.add(r)
    for a,r in plus:
        for b,t in minus:
            u=tuple(b*x+a*y for x,y in zip(r,t))
            g=math.gcd(*u)
            zero.add(tuple(x//g for x in u))
    rays,ms=[],[]
    for r in sorted(zero,key=lambda r:(supp(r).bit_count(),r)):
        m=supp(r)
        if not any(k&m==k for k in ms):
            rays.append(r)
            ms.append(m)
supports={0}
for r in rays:
    m=supp(r)
    supports.update([p|m for p in supports])
print("slack identities, extreme rays, supports:",len(eq),len(rays),len(supports),flush=True)

# Quotient the support sieve by all triangle symmetries.
perms=[]
for perm in it.permutations(range(3)):
    vi=[]
    for i,j in v:
        t=(i,j,4-i-j)
        vi.append(v.index((t[perm[0]],t[perm[1]])))
    perms.append(tuple(ixF[tuple(r[vi])] for r in F))
def orbit_tuple(c):
    return {tuple(c[j] for j in p) for p in perms}
def orbmask(m):
    return {sum(1<<i for i,j in enumerate(p) if m&(1<<j)) for p in perms}
for k in (3,4):
    assert set(R[k])==set().union(*(orbit_tuple(r) for r in R[k]))
H=max(max(r) for k in (3,4) for r in R[k])
def clause(r):
    return supp(r),sum(1<<((k-2)*n+i) for i,x in enumerate(r) for k in range(2,x+1))
c3,c4=([clause(r) for r in R[k]] for k in (3,4))
@cache
def options(q):
    top=q&~(q>>n)
    ans=[]
    while top:
        b=top&-top
        top^=b
        ans.append(sum(1<<j for j in range(b.bit_length()-1,(H-1)*n,n)))
    return ans

todo=supports.copy()
boxes=set()
ns=0
while todo:
    p=min(todo)
    orbit=orbmask(p)
    todo-=orbit
    three=antichain(q for s,q in c3 if s&p==s)
    if not three:
        continue
    four=antichain(q for s,q in c4 if s&p==s)
    if four and not four[0]:
        continue
    caps=[0]
    for q in four:
        nx=set()
        for u in caps:
            if u&q:
                nx.add(u)
            else:
                nx.update(u|b for b in options(q))
        caps=antichain(u for u in nx if any(not(u&t) for t in three))
        if not caps:
            break
    if caps:
        ns+=len(orbit)
    for u in caps:
        box=tuple(0 if not(p>>i&1) else next((k-1 for k in range(2,H+1)
                   if u>>((k-2)*n+i)&1),-1) for i in range(n))
        boxes.update(orbit_tuple(box))
print("threshold, surviving supports, boxes:",H,ns,len(boxes),flush=True)

# A box cap is -1 for infinity. Dropping lower bounds on s is safe for exclusion.
def mask(c):
    return sum(1<<((k-1)*n+i) for i,t in enumerate(c) if t>=0 for k in range(t+1,H+1))
def maximal(boxes):
    pairs=sorted(((mask(c),c) for c in boxes),key=lambda z:(z[0].bit_count(),z[0]))
    ans,post=[],[0]*(n*H)
    for m,c in pairs:
        possible=(1<<len(ans))-1
        omit=((1<<(H*n))-1)^m
        while possible and omit:
            b=omit&-omit
            possible&=~post[b.bit_length()-1]
            omit^=b
        if possible:
            continue
        slot=1<<len(ans)
        ans.append(c)
        while m:
            b=m&-m
            post[b.bit_length()-1]|=slot
            m^=b
    return ans
maxboxes=maximal(boxes)
reps=sorted({min(orbit_tuple(c)) for c in maxboxes})
print("maximal boxes, symmetry representatives:",len(maxboxes),len(reps),
      "elapsed",round(time.monotonic()-start,2),flush=True)
print("representatives by (zero caps, positive caps):",
      sorted(Counter((c.count(0),sum(x>0 for x in c)) for c in reps).items()),flush=True)

# Tighten each cap using the real slack cone. Each extreme ray's
# coefficient is bounded by every finite positive cap it meets.
from fractions import Fraction
def tighten(c):
    upper=[Fraction(0)]*n
    for r in rays:
        if any(x and z==0 for x,z in zip(r,c)):
            continue
        k=min((Fraction(z,x) for x,z in zip(r,c) if x and z>0),default=None)
        for i,x in enumerate(r):
            if x and upper[i] is not None:
                upper[i]=None if k is None else upper[i]+k*x
    return tuple(z if t is None else int(t) if z<0 else min(z,int(t))
                 for z,t in zip(c,upper))

isl=C.CDLL(ctypes.util.find_library("isl"))
P=C.c_void_p
def bind(name,ret,*args):
    f=getattr(isl,name)
    f.argtypes=list(args)
    f.restype=ret
    return f
ctx=bind("isl_ctx_alloc",P)()
read=bind("isl_set_read_from_str",P,P,C.c_char_p)
bounded=bind("isl_set_is_bounded",C.c_int,P)
count=bind("isl_set_count_val",P,P)
vstr=bind("isl_val_to_str",P,P)
free_set=bind("isl_set_free",P,P)
free_val=bind("isl_val_free",P,P)
c_free=C.CDLL(None).free
c_free.argtypes=[P]
c_free.restype=None
xd=["x%d"%i for i in range(B.shape[1])]
def form(r,names):
    return "".join(("%+d*%s"%(x,s)) for x,s in zip(r,names) if x).lstrip("+") or "0"
bforms=[(form(tuple(map(int,r)),xd),j) for r,j in zip(B,lift) if r.any()]
def boxcount(c):
    rhs={}
    for f,j in bforms:
        t=0 if j<0 else c[j]
        if t>=0:
            rhs[f]=min(rhs.get(f,t),t)
    text="{ ["+",".join(xd)+"] : "+" and ".join(f+" >= "+str(-z) for f,z in rhs.items())+" }"
    S=read(ctx,text.encode())
    assert S
    ok=bounded(S)
    assert ok>=0
    if not ok:
        free_set(S)
        return -1
    val=count(S)
    assert val
    s=vstr(val)
    num=int(C.string_at(s))
    c_free(s)
    free_val(val)
    free_set(S)
    return num

hist=Counter()
bad=[]
ucache={}
for k,c in enumerate(reps):
    if time.monotonic()-start>265:
        print("stopping after",k,"of",len(reps),"representatives",flush=True)
        break
    t=min(orbit_tuple(tighten(c)))
    if t not in ucache:
        ucache[t]=boxcount(t)
    h=ucache[t]
    hist[h]+=1
    if h<0 or h>=7:
        bad.append((c,t,h))
print("histogram of rigorous doubled-count upper bounds (-1=unbounded):",sorted(hist.items()))
print("tested, unresolved, examples:",sum(hist.values()),len(bad),bad[:3])
```
