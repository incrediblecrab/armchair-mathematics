```python
from functools import lru_cache
from itertools import product, combinations
from math import comb, gcd, prod
from time import monotonic

# Finish the one centered summand that timed out: t=5, H=S=2, sign minus.
t = 5
rho = (0, 1, 4, 6, 9)
start = monotonic()

@lru_cache(None)
def comp(d,n):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

@lru_cache(None)
def upto(d,n):
    return tuple(u for i in range(d+1) for u in comp(i,n))

@lru_cache(None)
def inc(u,j,k):
    return u[:j]+(u[j]+k,)+u[j+1:] if j < len(u) else u

def bad(u,b,c):
    return (u[0]==0 and b[0]+c[0]>0) or (u[1]==0 and b[1]+c[1]>1)

def add(v,i,a):
    a += v.get(i,0)
    if a: v[i]=a
    else: v.pop(i,None)

keys = [(u,b,c) for u,b,c in product(upto(4,5),upto(2,4),upto(2,4))
        if b<c and bad(u,b,c)]
idx = {x:i for i,x in enumerate(keys)}
n = len(keys)
assert n == 5320

def put(v,u,b,c,a,offset=0):
    if b==c or not a or not bad(u,b,c): return
    if b>c: b,c,a=c,b,-a
    add(v,offset+idx[u,b,c],a)

@lru_cache(None)
def expand(a):
    return tuple((b,(-1)**sum(b)*prod(comb(i,j) for i,j in zip(a,b)))
                 for b in product(*(range(i+1) for i in a[:4])))

M = []
for a,z in combinations(comp(2,5),2):
    J = [j for j in range(5) if a[j]+z[j]==0]
    for v in upto(4-len(J),5):
        row = {}
        for mask in range(1<<len(J)):
            u = v
            for i,j in enumerate(J):
                if mask>>i & 1: u=inc(u,j,1)
            co = (-1)**mask.bit_count()
            for b,x in expand(a):
                for c,y in expand(z): put(row,u,b,c,co*x*y)
        if row: M.append(row)

K = []
for (k,h,s),(l,g,a) in combinations(product(range(1,5),range(3),range(3)),2):
    if k+l>5 or h+g>2 or s+a>2: continue
    for u,b,c in product(comp(5-k-l,5),comp(2-h-g,4),comp(2-s-a,4)):
        if not bad(u,b,c): continue
        row = {}
        for j in range(5):
            if j<4 or g+a==0:
                x = inc(u,j,l),inc(b,j,g),inc(c,j,a)
                put(row,*x,1)
                put(row,*x,rho[j]+11*(u[j]+l),n)
            if j<4 or h+s==0:
                x = inc(u,j,k),inc(b,j,h),inc(c,j,s)
                put(row,*x,-1)
                put(row,*x,-rho[j]-11*(u[j]+k),n)
        put(row,u,b,c,-11*(l-k),n)
        if row: K.append(row)

# Packed rows store the constant part below n, the q coefficient above n.
# All operations before extracting tails are over Q, using primitive integers.
def reduce(v,B):
    while v:
        i = min(v)
        w = B.get(i)
        if w is None: break
        a,b = v[i],w[i]
        g = gcd(a,b)
        a,b = a//g,b//g
        if b!=1:
            for j in v: v[j]*=b
        for j,x in w.items(): add(v,j,-a*x)
        if v:
            g = gcd(*v.values())
            if g>1:
                for j in v: v[j]//=g
    return v

def insert(B,v):
    i = min(v)
    B[i] = v if v[i]>0 else {j:-x for j,x in v.items()}

const = {}
for v in sorted(M,key=len):
    w = reduce(v.copy(),const)
    if w: insert(const,w)
assert len(const)==1172
print("joint forbidden, marked rank, nonzero Koszul pencils:",n,len(const),len(K),flush=True)

active = sorted(K,key=len)
history = []
while True:
    B = const.copy()
    keep, tails = [], []
    for v in active:
        w = reduce(v.copy(),B)
        if not w: continue
        if min(w)<n:
            insert(B,w)
            keep.append(v)
        else:
            tails.append({j-n:a for j,a in w.items()})
    before = len(const)
    for v in sorted(tails,key=len):
        w = reduce(v,const)
        if w: insert(const,w)
    history.append((before,len(B),len(tails),len(const)-before))
    print("constant rank, pencil pivots, pure-q tails, new constants:",
          history[-1],"seconds",round(monotonic()-start,1),flush=True)
    if len(const)==before: break
    # Dropped rows are combinations of kept rows, constants, and q*tails.
    # All divided tails now belong to const, so the Q(q)-span is unchanged.
    active = keep

assert history[0][1] == history[-1][1] == 3096
print("exact projected ranks at zero and formal q:",3096,3096)
print("uncentered t=5 projected ranks (+,-):",
      17+147+147+1438+3340,17+113+147+1438+3096)
```
