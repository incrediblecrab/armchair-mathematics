```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

G = 2**24 * prod(2**d-1 for d in (2,6,8,12))
H = 2**16 * prod(2**d-1 for d in (2,4,6,8))
n = G//H
assert n == 69888 and G == n*H
for base in ("/usr/share/gap/pkg", "/usr/local/share/gap/pkg", "/opt/gap/pkg"):
    for path in Path(base).glob("*[Tt][Bb][Ll]*"):
        print("local character-table package:",path,flush=True)

def image(m,x):
    r = 0
    while x:
        t = x & -x
        r ^= m[t.bit_length()-1]
        x ^= t
    return r

def compose(l,r):
    return [image(l,v) for v in r]

def lut(m):
    t = np.zeros((4,256),dtype=np.uint32)
    for k in range(4):
        for j,c in enumerate(m[8*k:8*k+8]):
            t[k,1<<j:2<<j] = t[k,:1<<j] ^ c
    return t

def apply(t,x):
    return t[0,x&255] ^ t[1,(x>>8)&255] ^ t[2,(x>>16)&255] ^ t[3,(x>>24)&255]

axis = [tuple(2*s*(i==j) for j in range(4)) for i in range(4) for s in (1,-1)]
short = axis + list(product((1,-1),repeat=4))
long = [tuple(2*(s*(k==i)+t*(k==j)) for k in range(4))
        for i,j in combinations(range(4),2) for s,t in product((1,-1),repeat=2)]
idx = {a:i for i,a in enumerate(short)}
A,B = 1<<24,1<<25
I = [1<<i for i in range(26)]

def root_matrix(a):
    cols = I[:]
    for i,b in enumerate(short):
        if all(x==-y for x,y in zip(a,b)):
            coroot = A if a in axis else B ^ (A if a.count(-1)%2 else 0)
            cols[i] ^= coroot ^ (1<<idx[a])
        else:
            c = tuple(x+y for x,y in zip(a,b))
            if c in idx:
                cols[i] ^= 1<<idx[c]
    if a in idx:
        if a[0]%2:
            cols[24] ^= 1<<idx[a]
        if (sum(a)//2)%2:
            cols[25] ^= 1<<idx[a]
    return cols

mats = {a:root_matrix(a) for a in short+long}
assert all(compose(m,m)==I for m in mats.values())
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
gens = simple + [tuple(-x for x in a) for a in simple]
tables = [lut(mats[a]) for a in gens]
omega = np.array([A],dtype=np.uint32)
while True:
    old = len(omega)
    for t in tables:
        omega = np.union1d(omega,apply(t,omega))
    if len(omega)==old:
        break
assert len(omega)==n and all(image(mats[a],A)==A for a in long+axis)
print("actual B4 coset orbit:",len(omega),flush=True)

E = [1<<i for i in range(8)]
def pairing(x,y):
    return (x & (((y&15)<<4)|(y>>4))).bit_count() & 1

def natural(a):
    vs = [1 << (i+4*(x<0)) for i,x in enumerate(a) if x]
    if len(vs)==1:
        v, = vs
        return [x ^ (v if pairing(v,x) else 0) for x in E]
    v,w = vs
    return [x ^ (v if pairing(w,x) else 0) ^ (w if pairing(v,x) else 0) for x in E]

pairs = [(natural(a),mats[a]) for a in long+axis]
trans = {1:mats[axis[0]]}
queue = [1]
for v in queue:
    for s,m in pairs:
        w = image(s,v)
        if w not in trans:
            trans[w] = compose(m,compose(trans[v],m))
            queue.append(w)
assert len({tuple(m) for m in trans.values()})==255
assert all(compose(m,compose(trans[v],m))==trans[image(s,v)] for v in trans for s,m in pairs)

def fixed_cosets(a):
    a = list(a)
    fixed,word = [],[]
    for j in (0,4,1,5,2,6,3,7):
        x,y = a[j],E[j]
        if x!=y:
            if pairing(x,y):
                steps = [x^y]
            else:
                z = next(z for z in range(1,256) if pairing(x,z) and pairing(y,z)
                         and all(not pairing(x^z,v) for v in fixed))
                steps = [x^z,z^y]
            for t in steps:
                word.append(t)
                a = [v ^ (t if pairing(v,t) else 0) for v in a]
        fixed.append(y)
    assert a==E
    m = I[:]
    for t in word:
        m = compose(trans[t],m)
    f = int(np.count_nonzero(apply(lut(m),omega)==omega))
    assert f>=1
    return f

def pmul(a,b):
    v = 0
    while b:
        if b&1:
            v ^= a
        a <<= 1
        b >>= 1
    return v

def rem(a,b):
    while a.bit_length()>=b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def ppow(p,s):
    a = 1
    for _ in range(s):
        a = pmul(a,p)
    return a

def recip(p):
    return int(bin(p)[2:][::-1],2)

irred = []
for p in range(3,512,2):
    if all(rem(p,q) for q in irred if 2*(q.bit_length()-1)<=p.bit_length()-1):
        irred.append(p)
blocks = [(p,s) for p in irred for s in range(1,1+8//(p.bit_length()-1))]

def types(left=8,start=0,prefix=()):
    if not left:
        t = Counter(prefix)
        if all(t[recip(p),s]==m and not(p==3 and s%2 and m%2)
               for (p,s),m in t.items()):
            yield prefix
        return
    for j in range(start,len(blocks)):
        p,s = blocks[j]
        k = s*(p.bit_length()-1)
        if k<=left:
            yield from types(left-k,j,prefix+((p,s),))

def cyclic_cols(u,mod,k):
    u = rem(u,mod)
    for _ in range(k):
        yield u
        u = rem(u<<1,mod)

slots = list(combinations(range(8),2))
def wedge(x,y):
    return sum(1<<l for l,(i,j) in enumerate(slots)
               if ((x>>i & y>>j) ^ (x>>j & y>>i)) & 1)

def nullbasis(eqs):
    piv = {}
    for v in eqs:
        while v:
            j = v.bit_length()-1
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    free = [j for j in range(28) if j not in piv]
    basis = []
    for j in free:
        v = 1<<j
        for k,r in sorted(piv.items()):
            if (r&v).bit_count()&1:
                v |= 1<<k
        basis.append(v)
    return free,basis

def gl_centralizer(typ):
    c = 1
    for p in {p for p,s in typ}:
        d = p.bit_length()-1
        lens = [s for q,s in typ if p==q]
        power = d*sum(sum(s>=i for s in lens)**2 for i in range(1,max(lens)+1))
        for mult in Counter(lens).values():
            for j in range(1,mult+1):
                power -= d*j
                c *= (1<<(d*j))-1
        c <<= power
    return c

def centralizer_generators(info):
    for p,s,k,i,mod in info:
        for u in range(2,1<<k):
            if rem(u,p):
                g = E[:]
                g[i:i+k] = [v<<i for v in cyclic_cols(u,mod,k)]
                yield g
        for q,t,l,j,dmod in info:
            if p!=q or j==i:
                continue
            base = ppow(p,max(0,t-s))
            for z in range((p.bit_length()-1)*min(t,s)):
                g = E[:]
                for h,v in enumerate(cyclic_cols(base<<z,dmod,k)):
                    g[i+h] ^= v<<j
                yield g

def form_orbits(info,free,basis):
    k = len(free)
    N = 1<<k
    labels = np.arange(N,dtype=np.int32)
    cnt = N
    seen = {tuple(1<<i for i in range(k))}
    for g in centralizer_generators(info):
        ws = [wedge(g[i],g[j]) for i,j in (slots[b] for b in free)]
        act = tuple(sum(((v&w).bit_count()&1)<<j for j,w in enumerate(ws)) for v in basis)
        if act in seen:
            continue
        seen.add(act)
        perm = np.zeros(N,dtype=np.int32)
        for j,v in enumerate(act):
            perm[1<<j:2<<j] = perm[:1<<j] ^ v
        dest = labels[perm]
        dif = labels!=dest
        if np.any(dif):
            graph = coo_matrix((np.ones(int(dif.sum()),dtype=bool),
                                (labels[dif],dest[dif])),shape=(cnt,cnt))
            cnt,merge = connected_components(graph,directed=False)
            labels = merge[labels]
    _,first,counts = np.unique(labels,return_index=True,return_counts=True)
    for code,count in zip(first,counts):
        yield image(basis,int(code)),int(count)

def symplectic_coordinates(form,m):
    rows = [0]*8
    for k,(i,j) in enumerate(slots):
        if form>>k&1:
            rows[i] |= E[j]
            rows[j] |= E[i]
    def bil(x,y):
        return (image(rows,x)&y).bit_count()&1
    todo,es,fs = E[:],[],[]
    while todo:
        x = todo.pop(0)
        j = next((i for i,y in enumerate(todo) if bil(x,y)),None)
        if j is None:
            return None
        y = todo.pop(j)
        es.append(x)
        fs.append(y)
        todo = [z ^ (x if bil(z,y) else 0) ^ (y if bil(z,x) else 0) for z in todo]
    a = [sum(bil(image(m,z),w)<<j for j,w in enumerate(fs+es)) for z in es+fs]
    assert all(pairing(a[i],a[j])==pairing(E[i],E[j]) for i,j in slots)
    return a

# Index H-classes by rational canonical type and GL-centralizer orbit
# of a nonsingular invariant alternating form.
rows = []
alltypes = list(types())
for step,typ in enumerate(alltypes,1):
    if typ==((3,1),)*8:
        rows.append((E,H,fixed_cosets(E)))
    elif Counter(typ)==Counter({(3,1):6,(3,2):1}):
        a = [v ^ (1 if pairing(v,1) else 0) for v in E]
        rows.append((a,H//255,fixed_cosets(a)))
    else:
        info,m = [],[]
        for p,s in typ:
            k,i,mod = (p.bit_length()-1)*s,len(m),ppow(p,s)
            info.append((p,s,k,i,mod))
            m.extend(v<<i for v in cyclic_cols(2,mod,k))
        assert len(m)==8 and all(0<v<256 for v in m)
        free,basis = nullbasis([wedge(m[i],m[j])^(1<<l) for l,(i,j) in enumerate(slots)])
        cgl = gl_centralizer(typ)
        for form,length in form_orbits(info,free,basis):
            a = symplectic_coordinates(form,m)
            if a is not None:
                assert cgl%length==0 and H%(cgl//length)==0
                rows.append((a,cgl//length,fixed_cosets(a)))
    if step%15==0:
        print("rational types processed:",step,"/",len(alltypes),flush=True)

hist = Counter()
for a,c,f in rows:
    hist[f] += H//c
assert sum(hist.values())==H and hist[n]==1
# Each covered g occurs in exactly f(g) point stabilizers.
covered = sum(Fraction(n*mass,f) for f,mass in hist.items())
assert covered.denominator==1
D = G-int(covered)
print("H classes:",len(rows)," fixed-coset frequency on H:",sorted(hist.items()))
print("G, H, n, D, delta, 325D-89G:",G,H,n,D,Fraction(D,G),325*D-89*G)
print("H class certificate (8 natural matrix columns in hex, |C_H|, fixed cosets):")
for a,c,f in rows:
    print(bytes(a).hex(),c,f)
```
