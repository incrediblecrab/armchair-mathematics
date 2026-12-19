```python
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp

# Janko's J1 in dimension 7 over F_11. Enumerate the group itself so the
# subgroup indices and orbital intersection counts do not rely on an atlas.
def mul(A,B):
    return ((np.asarray(A,dtype=np.uint16) @ np.asarray(B,dtype=np.uint16)) % 11).astype(np.uint8)
def trans(A):
    return np.swapaxes(A,-1,-2)
I = np.eye(7,dtype=np.uint8)
s = np.roll(I,1,axis=1)
v = np.array([-3,2,-1,-1,-3,-1,-3])
t = np.array([a*np.roll(v,-i) for i,a in enumerate((1,-1,1,1,1,-1,-1))]) % 11
t = t.astype(np.uint8)
assert np.array_equal(mul(t,t.T),I)
if int(sp.Matrix(t.tolist()).det()) % 11 == 10:
    t = ((11-t)%11).astype(np.uint8)
assert int(sp.Matrix(t.tolist()).det()) % 11 == 1
S = [s,t]
N = 175560
E = np.empty((N,7,7),dtype=np.uint8)
E[0] = I
lookup = {I.tobytes():0}
lo,hi = 0,1
while lo<hi:
    end = hi
    for g in S:
        for w in mul(g,E[lo:hi]):
            k = w.tobytes()
            if k not in lookup:
                assert end<N, "matrix group exceeds the J1 order"
                lookup[k] = end
                E[end] = w
                end += 1
    lo,hi = hi,end
assert hi == N
def idx(A):
    return np.fromiter((lookup[w.tobytes()] for w in A.reshape(-1,7,7)),
                       dtype=np.int32,count=A.size//49).reshape(A.shape[:-2])
def conj_all(z,subset=None):
    B = E if subset is None else E[subset]
    return idx(mul(mul(B,E[z]),trans(B)))
def powers(z):
    p = [0]
    w = E[z]
    while not np.array_equal(w,I):
        p.append(lookup[w.tobytes()])
        w = mul(w,E[z])
    return np.array(p,dtype=np.int32)
conj_steps = [idx(mul(mul(g,E),g.T)) for g in S]
cc = np.full(N,-1,dtype=np.int32)
ccreps,orders = [],[]
for i in range(N):
    if cc[i]>=0:
        continue
    h = len(ccreps)
    ccreps.append(i)
    orders.append(len(powers(i)))
    cc[i] = h
    queue = [i]
    for j in queue:
        for f in conj_steps:
            z = f[j]
            if cc[z]<0:
                cc[z] = h
                queue.append(z)
order = np.array(orders)[cc]
print("J1 order",N,"element orders and populations",
      dict(sorted(Counter(map(int,order)).items())),flush=True)

def closure(gens,cap):
    seen = np.zeros(N,dtype=bool)
    front = np.array([0],dtype=np.int32)
    seen[0] = True
    count = 1
    while len(front):
        reach = np.unique(np.concatenate([idx(mul(E[g],E[front])) for g in gens]))
        front = reach[~seen[reach]]
        seen[front] = True
        count += len(front)
        if count>cap:
            return None
    return np.flatnonzero(seen)

tasks,cyclic_classes = [],set()
a = None
for z in ccreps[1:]:
    P = powers(z)
    tag = frozenset(int(cc[P[j]]) for j in range(1,len(P)) if gcd(j,len(P))==1)
    if tag in cyclic_classes:
        continue
    cyclic_classes.add(tag)
    H = np.flatnonzero(np.isin(conj_all(z),P))
    if 257<=N//len(H)<=4095:
        tasks.append((f"N(C{len(P)})",[z],H))
    if len(P)==11:
        a,Na = z,H

# Construct a Sylow 2-subgroup and compute its full normalizer.
invol = np.flatnonzero(order==2)
A = np.array([0],dtype=np.int32)
gen = []
for z in invol:
    if z not in A and all(np.array_equal(mul(E[z],E[h]),mul(E[h],E[z])) for h in gen):
        gen.append(int(z))
        A = np.r_[A,idx(mul(E[z],E[A]))]
        if len(A)==8:
            break
assert len(A)==8 and np.unique(A).size==8
H = np.flatnonzero(np.logical_and.reduce([np.isin(conj_all(z),A) for z in gen]))
tasks.append(("N(Sylow2)",gen,H))

# In PSL(2,11) a unipotent of order 11 and an involution can generate with
# product of order 3. Use a fixed Sylow 11 generator and test its partners.
# Check every generator power up to conjugacy inside J1.
seen_h = set()
assert a is not None
for z in powers(a)[1:]:
    for u in invol[order[idx(mul(E[z],E[invol]))]==3]:
        H = closure([z,u],660)
        if H is None or len(H)!=660 or H.astype(np.int32).tobytes() in seen_h:
            continue
        for g in Na:
            seen_h.add(np.sort(idx(mul(mul(E[g],E[H]),E[g].T))).tobytes())
        tasks.append(("order-660 (2,3,11)",[int(z),int(u)],H))
print("normalizers/coset candidates (label,index)",
      [(lab,N//len(H)) for lab,gen,H in tasks],flush=True)

def bits(a):
    while a:
        z = a & -a
        yield z.bit_length()-1
        a ^= z
def shells(rows):
    L = []
    seen = front = 1
    while front:
        L.append(list(bits(front)))
        reach = 0
        for j in L[-1]:
            reach |= rows[j]
        front = reach & ~seen
        seen |= front
    return L,seen==(1<<len(rows))-1
def intersection(M,L):
    b,c = [],[]
    for i,lev in enumerate(L):
        for j,out in ((i-1,c),(i+1,b)):
            if 0<=j<len(L):
                v = M[np.ix_(lev,L[j])].sum(axis=1)
                if np.any(v!=v[0]):
                    return None,(i,j,int(v.min()),int(v.max()))
                out.append(int(v[0]))
    return (tuple(b),tuple(c)),None
def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    B,C = (*b,0),(0,*c)
    a = [k-i-j for i,j in zip(B,C)]
    x = sp.Symbol("x")
    X = sp.Poly(x,x,domain=sp.QQ)
    one = X**0
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*C[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso)==d+1 and P.eval(k)==0
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-C[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
    def sign(t):
        if lo==hi:
            return int(sp.sign(t.eval(lo)))
        if t.is_zero or P.gcd(t).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while t.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(t.eval((l+h)/2)))
    tests = []
    for i in range(d//2+1,d-1):
        pol = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        signs = tuple(map(sign,pol))
        tests.append((i,signs))
        if signs==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in pol],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    if lo==hi:
        scores = [v.subs(x,lo) for v in scores]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

def screen(label,gens,H):
    cos = np.full(N,-1,dtype=np.int32)
    reps = []
    for i in range(N):
        if cos[i]<0:
            members = idx(mul(E[i],E[H]))
            assert np.all(cos[members]<0)
            cos[members] = len(reps)
            reps.append(i)
    V = E[reps]
    n = len(V)
    assert n*len(H)==N
    color = np.full(n,-1,dtype=np.int32)
    seeds,sizes = [],[]
    for j in range(n):
        if color[j]<0:
            orb = np.unique(cos[idx(mul(E[H],V[j]))])
            assert np.all(color[orb]<0)
            color[orb] = len(seeds)
            seeds.append(j)
            sizes.append(len(orb))
    r = len(seeds)
    if r<6:
        print(label,n,"rank",r,"excluded",flush=True)
        return Counter(low_rank=1)
    Q = np.empty((r,r,r),dtype=np.int16)
    for h,v in enumerate(seeds):
        dest = cos[idx(mul(V[v],V))]
        assert dest[0]==v and np.unique(dest).size==n
        Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
    sizes = np.array(sizes)
    assert np.all(Q.sum(axis=2)==sizes[:,None])
    assert np.all((Q[:,:,0]!=0).sum(axis=1)==1)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good,fail = [],[],Counter()
    hist,multi = Counter(),Counter()
    def test(M,L,names):
        arr,witness = intersection(M,L)
        if arr:
            good.append((names,arr))
        else:
            fail[witness[0]] += 1
    for j in range(1,r):
        t = int(rev[j])
        if t<j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        rows = [int.from_bytes(w.tobytes(),"little") for w in
                np.packbits(M!=0,axis=1,bitorder="little")]
        L,connected = shells(rows)
        if not connected:
            print(label,n,r,"imprimitive, disconnected orbital",j,flush=True)
            return Counter(imprimitive=1)
        d = len(L)-1
        hist[d] += 1
        if d>=5:
            rel = tuple(sorted({j,t}))
            live.append((rel,rows,M))
            test(M,L,(rel,))
    def extend(start,rows,M,names):
        for z in range(start,len(live)):
            rel,extra,add = live[z]
            both = [a|b for a,b in zip(rows,extra)]
            L,connected = shells(both)
            assert connected
            d = len(L)-1
            multi[d] += 1
            if d>=5:
                mat = M+add
                test(mat,L,names+(rel,))
                extend(z+1,both,mat,names+(rel,))
    for z,(rel,rows,M) in enumerate(live):
        extend(z+1,rows,M,(rel,))
    print("J1",label,"degree,rank",n,r,"single diam",dict(sorted(hist.items())),
          "visited multi diam",dict(sorted(multi.items())),
          "first nonuniform shell",dict(sorted(fail.items())),"DR",len(good),flush=True)
    for names,arr in good:
        print("  subgroup or normalizer-defining matrices",E[gens].tolist(),
              "orbital transporters",[[V[seeds[j]].tolist() for j in rel] for rel in names],
              "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
    return Counter(actions=1,singles=sum(hist.values()),multi=sum(multi.values()),
                   covered=(1<<sum(hist.values()))-1,
                   d_ge5=len(good)+sum(fail.values()),DR=len(good))

tot = Counter()
for label,gen,H in tasks:
    tot.update(screen(label,gen,H))
print("J1 batch totals",dict(tot),flush=True)
```
