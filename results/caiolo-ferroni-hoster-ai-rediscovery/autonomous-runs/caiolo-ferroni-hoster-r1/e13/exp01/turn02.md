```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial
import numpy as np
import sympy as sp

# Independent computation for k=4, using 45 ordinary integer evaluations
# instead of Kronecker encoding. Multiplication by 4 modulo 9 exchanges
# the colors between k=2 and k=4 (the step 8 is the reversed step 1).
n, k, V = 9, 4, 511
edges = [(i, (i+h) % n) for h in (1,k) for i in range(n)]
ends = [(1<<i) | (1<<j) for i,j in edges]
N = 1 << len(edges)
pop = int.bit_count
points = [(1+i,1+j) for i in range(9) for j in range(9-i)]
L = len(points)
i22 = points.index((2,2))

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

def table(images):
    a = [0]*(1<<len(images))
    for i in range(1,len(a)):
        e = i & -i
        a[i] = a[i^e] | (1<<images[e.bit_length()-1])
    return a

va, ea = [], []
for d in (-1,1):
    for h in range(n):
        vf = [(h+d*i) % n for i in range(n)]
        va.append(table(vf))
        ea.append(tuple(table([vf[i if d==1 else (i+j)%n] for i in range(n)])
                        for j in (1,k)))
vc = [min(v[a] for v in va) for a in range(512)]
reps = sorted(set(vc), key=lambda a:(pop(a),a))
ind = [sum(1<<j for j,e in enumerate(ends) if e & a == e) for a in range(512)]

@cache
def merge(part,j):
    i,h = edges[j]
    a = next(c for c in part if c & (1<<i))
    b = next(c for c in part if c & (1<<h))
    if a==b:
        return part
    return tuple(sorted([c for c in part if c!=a and c!=b]+[a|b]))

@cache
def closure(part):
    return sum(ind[c] for c in part)

part = [tuple(1<<i for i in range(n))]*N
rk = bytearray(N)
cl = [0]*N
for s in range(1,N):
    e = s & -s
    c = merge(part[s^e],e.bit_length()-1)
    part[s] = c
    rk[s] = n-len(c)
    cl[s] = closure(c)
del part

# Flag counts for the graphic restriction on an active edge set.
# A 64-bit lane suffices even summed over all 2^18 simple subgraphs:
# each rank-selected chain extends to one of at most 18!/(18-8)!
# ordered choices of forest edges for a maximal chain.
def width(r):
    return 1<<max(0,r-1)

gf, marked = [0]*N, [0]*N
for s in range(N):
    if gf[s]:
        continue
    f = 1
    t = (s-1)&s
    while t:
        if cl[t] & s == t:
            f += marked[t]
        t = (t-1)&s
    m = f << (64*(1<<(rk[s]-1))) if s else 0
    for la,ha in ea:
        u = la[s&V] | (ha[s>>9]<<9)
        gf[u], marked[u] = f,m
del marked
lane = (1<<64)-1

def typ(s):
    return rk[s],pop(cl[s]>>9),pop(s>>9),pop(cl[s]&V),pop(s&V)

@cache
def weights(t,mb,ab,mr,ar):
    def cyc(x,e):
        h = 9-e
        return ((x-1)**h+(-1)**h*(x-1))//x
    if t==8:
        return np.array([cyc(p,ab)*cyc(q,ar) for p,q in points],dtype=object)
    return np.array([p**(t-mb)*(p-1)**(mb-ab)*q**(t-mr)*(q-1)**(mr-ar)
                     for p,q in points],dtype=object)

balanced = {}
for a in reps:
    blocks = Counter()
    for s in subs(ind[a]):
        blocks[typ(s)] += gf[s]
    arr = {}
    for key,v in blocks.items():
        t = key[0]
        if t not in arr:
            arr[t] = np.zeros((width(t),L),dtype=object)
        fs = [(v>>(64*j)) & lane for j in range(width(t))]
        arr[t] += np.outer(np.array(fs,dtype=object),weights(*key))
    balanced[a] = arr
del gf

# Count actual connected balanced flats at (2,2), independently of
# chromatic polynomials; compare even the multiplicity of each edge set.
direct = {}
for a in reps:
    if not a:
        continue
    verts = [i for i in range(n) if (a>>i)&1]
    subedges = [(1<<j,i,h,2 if j<9 else 1) for j,(i,h) in enumerate(edges)
                if (ind[a]>>j)&1]
    hist = Counter()
    pots = [0]*n
    for vals in product(range(4),repeat=len(verts)-1):
        for i,v in zip(verts[1:],vals):
            pots[i] = v
        s = sum(e for e,i,h,bit in subedges if not ((pots[i]^pots[h]) & bit))
        if rk[s]==len(verts)-1:
            hist[s] += 1
    for s in subs(ind[a]):
        if rk[s]==len(verts)-1:
            assert hist[s]==weights(*typ(s))[i22]
    direct[a] = sum(hist.values())

dp = [[0]*10 for a in range(512)]
dp[0][0] = 1
for a in range(1,512):
    first = a & -a
    for h in subs(a^first):
        b = first|h
        for j in range(pop(a^b)+1):
            dp[a][j+1] += direct[vc[b]]*dp[a^b][j]
direct_ranks = [sum(dp[V^z][9-j] for z in range(512)) for j in range(10)]

@cache
def split(u,b):
    # Project flags of a product onto each factor, deleting repeats.
    ll,rr,mm,start = [],[],[],[]
    for mask in range(width(u+b)):
        cuts = [0]+[j for j in range(1,u+b) if (mask>>(j-1))&1]+[u+b]
        gaps = [y-x for x,y in zip(cuts,cuts[1:])]
        row = Counter()
        for inc in product(*(range(d+1) for d in gaps)):
            if sum(inc)!=u:
                continue
            l=r=i=j=0
            for x,d in zip(inc[:-1],gaps[:-1]):
                i+=x
                j+=d-x
                if 0<i<u: l |= 1<<(i-1)
                if 0<j<b: r |= 1<<(j-1)
            row[l,r]+=1
        start.append(len(ll))
        for (l,r),count in row.items():
            ll.append(l); rr.append(r); mm.append(count)
    return np.array(ll),np.array(rr),np.array(mm)[:,None],np.array(start)

flags = {0:np.ones((1,L),dtype=object)}
for a in reps[1:]:
    rank = pop(a)
    out = np.zeros((width(rank),L),dtype=object)
    out[0,:] = 1
    choices = Counter((vc[z],vc[a^z]) for z in subs(a) if z!=a)
    for (z,c),copies in choices.items():
        F,u = flags[z],pop(z)
        for b,B in balanced[c].items():
            t = u+b
            if not 0<t<rank:
                continue
            if not b:
                add = F*B[0]
            elif not u:
                add = B*F[0]
            else:
                l,r,m,start = split(u,b)
                add = np.add.reduceat(F[l]*B[r]*m,start,axis=0)
            off = 1<<(t-1)
            out[off:off+width(t)] += copies*add
    flags[a] = out

f = flags[V]
assert direct_ranks == [1]+[f[1<<(j-1),i22] for j in range(1,9)]+[1]
print("k=4 direct ranks at (2,2):",direct_ranks,flush=True)

# Expand A^{-1}Z(-x) directly. For a fixed internal rank set T,
# the final jump d combines Z(-x)_d-A_d, yielding [d]_x instead
# of [d+1]_x; the total sign is (-1)^(r+1+|T|).
def times_ones(v,length):
    w = [0]*(len(v)+length-1)
    for i,c in enumerate(v):
        for j in range(length):
            w[i+j] += c
    return w

H = np.zeros((9,L),dtype=object)
for mask in range(256):
    cuts = [0]+[j for j in range(1,9) if (mask>>(j-1))&1]+[9]
    w = [(-1)**pop(mask)]
    for i,j in zip(cuts,cuts[1:]):
        w = times_ones(w,j-i+(j!=9))
    H += np.outer(np.array(w,dtype=object),f[mask])
assert np.array_equal(H,H[::-1])
rem = H.copy()
gamma = []
for j in range(5):
    g = rem[j].copy()
    gamma.append(g)
    for h in range(9-2*j):
        rem[j+h] -= comb(8-2*j,h)*g
assert not np.any(rem)
grid = dict(zip(points,zip(*gamma)))
assert grid[2,2]==(2494200,368941182,4316478096,7476904902,1104105837)
assert grid[2,3]==(12275452,1926044891,23181476331,40894592174,6117067492)

# A rank-t balanced component ensemble has total multiplicity degree <=t:
# the two coordinates have combined degree <=2t-|S|<=t. Smaller zero
# blocks contribute degree at most their rank. A flag's last proper
# rank is <=8, so the 45-point triangular interpolation is unisolvent.
CB = {}
for a in range(9):
    for b in range(9-a):
        v = [0]*5
        for i in range(a+1):
            for j in range(b+1):
                m = (-1)**(a+b-i-j)*comb(a,i)*comb(b,j)
                for h,y in enumerate(grid[i+1,j+1]):
                    v[h] += m*y
        CB[a,b] = v

def falling(a):
    w = [1]
    for j in range(a):
        w = [x-j*y for x,y in zip([0]+w,w+[0])]
    return w

C = {ab:[0]*5 for ab in CB}
for (a,b),vals in CB.items():
    u = factorial(8)//(factorial(a)*factorial(b))
    for i,x in enumerate(falling(a)):
        for j,y in enumerate(falling(b)):
            for h,v in enumerate(vals):
                C[i,j][h] += u*x*y*v
for v in C.values():
    assert all(x%factorial(8)==0 for x in v)
    v[:] = [x//factorial(8) for x in v]

def G(p,q):
    return tuple(sum(v[h]*(p-1)**a*(q-1)**b for (a,b),v in C.items()) for h in range(5))
assert all(G(p,q)==v for (p,q),v in grid.items())
for a,b,sign in [(0,1,1),(1,32,-1),(1,4,1),(1,1,-1),(1,0,1)]:
    vals = [sign*sum(y*(-a)**h*b**(4-h) for h,y in enumerate(v)) for v in C.values()]
    print("endpoint", (a,b),"minimum signed integer coefficient in shifted power basis",
          min(vals),"strictly correct",sum(x>0 for x in vals),"/",len(vals))
for j in (1,2,3):
    R = Counter()
    for (a,b),u in C.items():
        for (c,d),v in C.items():
            R[a+c,b+d] += (comb(4,j-1)*comb(4,j+1)*u[j]*v[j]
                            -comb(4,j)**2*u[j-1]*v[j+1])
    print("normalized Newton difference",j,"min numerator coefficient",min(R.values()),
          "strictly positive",sum(x>0 for x in R.values()),"/",len(R))

x = sp.symbols("x")
for p,q in [(1,1),(1,256),(256,1),(2,2),(2,2**16),(2**16,2),(3**9,3),(3,3**9)]:
    g = G(p,q)
    poly = sp.Poly.from_list(g[::-1],x)
    count = sum(m*int(h.count_roots(-sp.oo,0)) for h,m in poly.sqf_list()[1])
    print("k=4",p,q,"gamma" if max(p,q)<=2 else "gamma degree",
          g if max(p,q)<=2 else poly.degree(),"negative roots with multiplicity",count,
          "discriminant sign",sp.sign(poly.discriminant()))
print("H*(2,2), ascending",H[:,i22].tolist())
```
