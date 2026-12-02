```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod
import shutil
import subprocess

Horder = 2**16 * prod(2**i - 1 for i in (2, 4, 6, 8))
Gorder = 2**24 * prod(2**i - 1 for i in (2, 6, 8, 12))
assert Gorder == 69888 * Horder
print("Group orders and index:", Gorder, Horder, Gorder // Horder, flush=True)

if shutil.which("gap"):
    script = r'''
SizeScreen([4096,40]);;
h:=CharacterTable("S8(2)");; g:=CharacterTable("F4(2)");;
if h<>fail and g<>fail then
  f:=GetFusionMap(h,g);;
  if f=fail then
    fs:=PossibleClassFusions(h,g);;
    Print("Exhaustive possible fusions: ",Length(fs),"\n");
  else
    fs:=[f];; Print("Stored CTblLib fusion\n");
  fi;
  zg:=SizesConjugacyClasses(g);; zh:=SizesConjugacyClasses(h);;
  vals:=[];;
  for a in fs do
    miss:=Difference([1..Length(zg)],Set(a));;
    d:=Sum(zg{miss});;
    fix:=List([1..Length(zg)],i->
      SizesCentralizers(g)[i]*Sum(Filtered([1..Length(a)],j->a[j]=i),j->zh[j])/Size(h));;
    if fix[1]<>69888 or not ForAll(fix,IsInt) or Sum([1..Length(zg)],i->zg[i]*fix[i])<>Size(g) then
      Error("invalid fixed-point character");
    fi;
    if not d in vals then
      Add(vals,d);
      Print("fusion: ",a,"\n");
      Print("missed [index,name,size]: ",List(miss,i->[i,ClassNames(g)[i],zg[i]]),"\n");
      Print("D=",d," delta=",d/Size(g)," 325D-89|G|=",325*d-89*Size(g),"\n");
    fi;
  od;
  Print("distinct D: ",Set(vals),"\n");
  if Length(vals)=1 then Print("CERTIFIED_TABLE_RESULT\n"); fi;
fi;
QUIT;
'''
    try:
        run = subprocess.run([shutil.which("gap"), "-q", "-b", "-T"],
                             input=script, text=True, capture_output=True, timeout=100)
        print(run.stdout, run.stderr, flush=True)
        if "CERTIFIED_TABLE_RESULT" in run.stdout.splitlines():
            raise SystemExit
    except subprocess.TimeoutExpired:
        print("Table computation timed out; using the explicit module.", flush=True)

# Offline alternative: compute F(h) on the actual coset orbit for every
# Sp8(2)-class, then use 1-delta = sum_h 1/(|H| F(h)).
import numpy as np

def lin(cols, x):
    y = 0
    while x:
        b = x & -x
        y ^= cols[b.bit_length()-1]
        x ^= b
    return y

def mul(a, b):
    return tuple(lin(a, v) for v in b)

def span(cols):
    a = [0]
    for v in cols:
        a += [x ^ v for x in a]
    return a

def lut(cols):
    return [np.array(span(cols[i:i+8]), dtype=np.uint32)
            for i in range(0, len(cols), 8)]

def apply(t, x):
    y = np.zeros_like(x, dtype=np.uint32)
    for i, a in enumerate(t):
        y ^= a[(x >> (8*i)) & 255]
    return y

def neg(r):
    return tuple(-i for i in r)

def plus(r, s, k=1):
    return tuple(i+k*j for i, j in zip(r, s))

e = [tuple(2*int(i == j) for j in range(4)) for i in range(4)]
axis = [v for u in e for v in (u, neg(u))]
short = axis + list(product((-1, 1), repeat=4))
idx = {v:i for i,v in enumerate(short)}
roots = set(short) | {plus(r,s) for r,s in combinations(axis,2) if r != neg(s)}
assert len(roots) == 48
I26 = tuple(1 << i for i in range(26))
a, b = I26[24:]
def coroot(r):
    if r in axis:
        return a
    return b ^ (a if r.count(-1) % 2 else 0)

# The 26-dimensional ideal in the Chevalley Lie algebra in characteristic 2:
# 24 short-root vectors and the two independent short coroots a,b.
def rootgen(r):
    M = list(I26)
    for j,s in enumerate(short):
        if s == neg(r):
            M[j] ^= coroot(r) ^ (1 << idx[r])
            continue
        p = 0
        while plus(s,r,-p-1) in roots:
            p += 1
        k = 1
        while (t := plus(s,r,k)) in roots:
            if comb(p+k,k) % 2:
                M[j] ^= 1 << idx[t]
            k += 1
    for j,c in ((24,r[0]), (25,sum(r)//2)):
        if c % 2:
            M[j] ^= 1 << idx[r]
    M = tuple(M)
    assert mul(M,M) == I26
    return M

simple = [plus(e[i], e[i+1], -1) for i in range(3)] + [e[3], (1,-1,-1,-1)]
gens = [rootgen(s) for r in simple for s in (r,neg(r))]
hg = gens[:8]
assert all(m[24] == a for m in hg)

def orbit(seed, gens):
    seen = np.zeros(1 << 26, dtype=bool)
    front = np.array([seed],dtype=np.uint32)
    seen[seed] = True
    levels = [front]
    tabs = [lut(m) for m in gens]
    while len(front):
        more = []
        for t in tabs:
            y = apply(t,front)
            y = y[~seen[y]]
            seen[y] = True
            if len(y):
                more.append(y)
        if not more:
            break
        front = np.concatenate(more)
        levels.append(front)
    return np.concatenate(levels)

omega = orbit(a, gens)
assert len(omega) == 69888
print("Explicit coset orbit:", len(omega), flush=True)

# On the eight axis-root vectors modulo a, H acts on its natural
# symplectic module. Lift all 255 symplectic transvections to 26 dimensions.
I8 = tuple(1 << i for i in range(8))
def quotient(m):
    return tuple(x & 255 for x in m[:8])

def pair(x,y):
    return ((((x & 85) << 1) | ((x & 170) >> 1)) & y).bit_count() & 1

trans = {1 << 6:hg[6]}
qgens = list(map(quotient,hg))
todo = list(trans)
for v in todo:
    for m,q in zip(hg,qgens):
        w = lin(q,v)
        if w not in trans:
            trans[w] = mul(m,mul(trans[v],m))
            todo.append(w)
assert len(trans) == 255
assert all(quotient(m) == tuple(x ^ (v if pair(x,v) else 0) for x in I8)
           for v,m in trans.items())

def lift(q):
    cols = list(q)
    M = I26
    for i,y in enumerate(I8):
        x = cols[i]
        if x == y:
            continue
        if pair(x,y):
            vs = [x ^ y]
        else:
            z = next(z for z in range(1,256) if pair(x,z) and pair(y,z)
                     and all(not pair(x^z,t) for t in I8[:i]))
            vs = [x^z, z^y]
        for v in vs:
            cols = [t ^ (v if pair(t,v) else 0) for t in cols]
            M = mul(M,trans[v])
    assert tuple(cols) == I8 and quotient(M) == tuple(q)
    return M

# Enumerate Sp8 classes as GL8 rational forms A together with a
# C_GL8(A)-orbit of nonsingular A-invariant alternating forms.
def rem(p,f):
    while p.bit_length() >= f.bit_length():
        p ^= f << (p.bit_length()-f.bit_length())
    return p

def polymul(p,q):
    return lin([p << i for i in range(q.bit_length())],q)

@cache
def pp(f,k):
    return polymul(f,pp(f,k-1)) if k else 1

irr = []
for d in range(1,9):
    for f in range((1<<d)+1,1<<(d+1),2):
        if all(rem(f,g) for g in irr if 2*(g.bit_length()-1) <= d):
            irr.append(f)
blocks = sorted((k*(f.bit_length()-1),f,k) for f in irr
                for k in range(1,1+8//(f.bit_length()-1)))

def types(n,start=0,prefix=()):
    if not n:
        c = Counter(prefix)
        if all(c[f,k] == c[int(bin(f)[2:][::-1],2),k] and
               not (f == 3 and k%2 and c[f,k]%2) for f,k in c):
            yield prefix
        return
    for j in range(start,len(blocks)):
        d,f,k = blocks[j]
        if d > n:
            break
        yield from types(n-d,j,prefix+((f,k),))

pairs = list(combinations(range(8),2))
pbit = {p:1<<i for i,p in enumerate(pairs)}
@cache
def wedge(x,y):
    if not x or not y or x == y:
        return 0
    if x & (x-1):
        return wedge(x & -x,y) ^ wedge(x & (x-1),y)
    if y & (y-1):
        return wedge(x,y & -y) ^ wedge(x,y & (y-1))
    return pbit[tuple(sorted((x.bit_length()-1,y.bit_length()-1)))]

def nullbasis(rows):
    rows = list(rows)
    piv = []
    for j in range(28):
        z = len(piv)
        h = next((h for h in range(z,len(rows)) if rows[h] >> j & 1),None)
        if h is None:
            continue
        rows[z],rows[h] = rows[h],rows[z]
        for h in range(len(rows)):
            if h != z and rows[h] >> j & 1:
                rows[h] ^= rows[z]
        piv.append(j)
    free = [j for j in range(28) if j not in piv]
    return free, [(1<<j) | sum(1<<p for i,p in enumerate(piv) if rows[i]>>j&1)
                  for j in free]

def matchings(V):
    if not V:
        yield 0
    else:
        for i in range(1,len(V)):
            for m in matchings(V[1:i]+V[i+1:]):
                yield m | pbit[V[0],V[i]]
pfaff_terms = list(matchings(tuple(range(8))))

def symplectic_basis(B):
    def beta(x,y):
        return (wedge(x,y) & B).bit_count() % 2
    v = list(I8)
    out = []
    while v:
        x = v.pop(0)
        y = next(y for y in v if beta(x,y))
        v.remove(y)
        v = [u ^ (x if beta(u,y) else 0) ^ (y if beta(u,x) else 0) for u in v]
        out.extend((x,y))
    return out

def rational_classes(typ):
    data = []
    A = []
    for f,k in typ:
        mod = pp(f,k)
        n = mod.bit_length()-1
        off = len(A)
        data.append((f,k,n,mod,off))
        A.extend(rem(1<<(j+1),mod)<<off for j in range(n))
    free, basis = nullbasis([wedge(A[i],A[j]) ^ pbit[i,j] for i,j in pairs])
    dim = len(basis)
    form = np.zeros(1<<dim,dtype=np.uint32)
    for i,col in enumerate(basis):
        form[1<<i:2<<i] = form[:1<<i] ^ col
    alive = np.zeros(len(form),dtype=bool)
    for mask in pfaff_terms:
        alive ^= (form & mask) == mask
    if not alive.any():
        return

    cgl = Fraction(1 << sum((f.bit_length()-1)*min(k,l)
                             for f,k in typ for g,l in typ if f==g))
    for (f,k),m in Counter(typ).items():
        cgl *= prod(1-Fraction(1,1<<((f.bit_length()-1)*j)) for j in range(1,m+1))
    assert cgl.denominator == 1

    # Elementary inter-block module maps, and units on each cyclic block,
    # generate the automorphisms of the F2[x]-module of A.
    actions = set()
    for si,(f,k,n,mod,off) in enumerate(data):
        for ti,(g,l,nt,mt,ot) in enumerate(data):
            if f != g:
                continue
            if si == ti:
                vals = (v for v in range(1,1<<n) if rem(v,f))
            else:
                vals = (pp(f,max(l-k,0))<<j for j in range((f.bit_length()-1)*min(k,l)))
            for v in vals:
                M = list(I8)
                for j in range(n):
                    M[off+j] = (v<<ot) ^ (I8[off+j] if si != ti else 0)
                    v = rem(v<<1,mt)
                rows = [wedge(M[pairs[i][0]],M[pairs[i][1]]) for i in free]
                actions.add(tuple(sum(((row&col).bit_count()%2)<<j for j,row in enumerate(rows))
                                  for col in basis))
    actions.discard(tuple(1<<i for i in range(dim)))
    tabs = [lut(m) for m in actions]

    for seed in np.flatnonzero(alive):
        if not alive[seed]:
            continue
        front = np.array([seed],dtype=np.uint32)
        alive[seed] = False
        length = 1
        while len(front):
            more = []
            for t in tabs:
                y = apply(t,front)
                y = y[alive[y]]
                alive[y] = False
                if len(y):
                    more.append(y)
                    length += len(y)
            if not more:
                break
            front = np.concatenate(more)
        Q = symplectic_basis(int(form[seed]))
        inv = {v:i for i,v in enumerate(span(Q))}
        q = tuple(inv[lin(A,v)] for v in Q)
        size = Horder * length / cgl
        assert size.denominator == 1
        yield q, int(size)

hist = Counter()
records = []
def record(q,n):
    m = lift(q)
    fix = int(np.count_nonzero(apply(lut(m),omega) == omega))
    assert fix > 0
    hist[fix] += n
    records.append((bytes(q).hex(),n,fix))

record(I8,1)
record(quotient(hg[6]),255)
for typ in types(8):
    if typ.count((3,1)) >= 6 and all(f == 3 for f,k in typ):
        continue  # identity and the rank-one transvection
    for q,n in rational_classes(typ):
        record(q,n)
assert sum(hist.values()) == Horder, (sum(hist.values()), Horder)
delta = 1-sum(Fraction(n,Horder*f) for f,n in hist.items())
D = delta * Gorder
assert D.denominator == 1
print("H-class certificate (eight GF(2) columns in hex, H-class size, fixed cosets):")
print(records)
print("H elements by number of fixed cosets:", sorted(hist.items()))
print("H classes:",len(records),"D:",int(D),"delta:",delta,"325D-89|G|:",325*D-89*Gorder)
```
