```python
from pathlib import Path
from tempfile import mkdtemp
import ctypes.util, sys, time

work = Path(mkdtemp(prefix="schett-root-parity-"))
print("WORK", work, flush=True)
src = r'''
from functools import cache
from itertools import permutations
from math import comb, gcd, prod
import pickle, time
from pathlib import Path

HERE = Path(__file__).parent

@cache
def columns(k):
    # k = input exponent + block size; h is the Lagrange index.
    A = [comb(k-h, h) for h in range(k//2+1)]
    B = [0] + [comb(k-h-1, h-1) for h in range(1, k//2+1)]
    return A, B, [a+b for a,b in zip(A,B)]

def blank(n):
    m = n//2
    return [[0]*(m-i+1) for i in range(m+1)]

def insert(F, n, r):
    # F[i][j] counts full-root monomials at size n with
    # exponents (2i+1-e,2j+e,2(m-i-j)+e), e=n%2.
    e, m, f = n%2, n//2, (n+r)%2
    out = blank(n+r)
    for i, row in enumerate(F):
        a = 2*i+1-e
        _, bx, lx = columns(a+r)
        ix = (a+r-1+f)//2
        for j, v in enumerate(row):
            if not v:
                continue
            b, c = 2*j+e, 2*(m-i-j)+e
            _, by, ly = columns(b+r)
            az, _, lz = columns(c+r)
            jy = (b+r-f)//2
            for hx in range(max(0,r-len(ly)-len(lz)+2),min(r,len(lx)-1)+1):
                dest = out[ix-hx]
                l, q, rem = lx[hx], bx[hx], r-hx
                for hy in range(max(0,rem-len(lz)+1),min(rem,len(ly)-1)+1):
                    hz = rem-hy
                    # det(diag(A+B) - ones * B^T), expanded in column z
                    w = l*ly[hy]*az[hz] - (q*ly[hy]+l*by[hy])*lz[hz]
                    dest[jy-hy] += v*w
    return out

@cache
def prefix(word):
    if not word:
        return [[1]]
    return insert(prefix(word[:-1]), sum(word[:-1]), word[-1])

def total(word):
    n = 0
    v = 1
    for r in word:
        n += r
        v *= comb(n+r,r)
    return v//(n+1)

def unpack(F, bits, channel):
    mask = (1<<bits)-1
    return [[(v>>(bits*channel)) & mask for v in row] for row in F]

def split(F):
    # (x+z)H = F_x+F_z since (1-uV)(U+W)=x+z.
    # F_z is F_x with x,z exchanged. For each fixed j, if E_i,O_i
    # are the actual even/odd root-degree parts, F_i=E_i+O_i and
    # F_{m-i-j}=E_i+O_{i-1}, with O_{-1}=0.
    m = len(F)-1
    prev = [0]*(m+1)
    E = []
    for i,row in enumerate(F):
        assert row == row[::-1]
        erow = []
        for j,v in enumerate(row):
            prev[j] += v - F[m-i-j][j]
            assert 0 <= prev[j] <= v
            erow.append(v-prev[j])
        E.append(erow)
    return E

def save_batch(path, pairs, indices):
    records = []
    for word,F in pairs:
        assert sum(map(sum,F)) == total(word)
        E = split(F)
        for i in indices:
            records.append((word,i,F[i],E[i]))
    with path.open('wb') as out:
        pickle.dump(records,out,protocol=5)
    return len(records)

def first(R):
    words = [(2*R,)+p+(2*R,) for p in permutations((1,3,4))]
    n = sum(words[0][:-1])
    bits = max(total(w).bit_length() for w in words)
    fs = [prefix(w[:-1]) for w in words]
    packed = [[sum(f[i][j]<<(bits*k) for k,f in enumerate(fs))
               for j in range(len(row))] for i,row in enumerate(fs[0])]
    final = insert(packed,n,2*R)
    pairs = [(w,unpack(final,bits,k)) for k,w in enumerate(words)]
    prefix.cache_clear()
    return save_batch(HERE/f'A{R:02}.pkl',pairs,range((n+2*R)//2-5))

def second(a):
    records = []
    for b in range(2,25):
        w = (2*a,1,2*b+1,2)
        for word in (w,w[::-1]):
            F = insert(prefix(word[:-1]),sum(word[:-1]),word[-1])
            assert sum(map(sum,F)) == total(word)
            E = split(F)
            center = sum(word)//4
            for i in range(center-1,center+2):
                records.append((word,i,F[i],E[i]))
    with (HERE/f'B{a:02}.pkl').open('wb') as out:
        pickle.dump(records,out,protocol=5)
    prefix.cache_clear()
    return len(records)

def gamma(S):
    d = len(S)-1
    c = S[:d//2+1]
    for k in range(len(c)):
        for j in range(k+1,len(c)):
            c[j] -= c[k]*comb(d-2*k,j-k)
    return c

def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return f
    g = gcd(*f)
    return [v//g for v in f] if g>1 else f

def signed_rem(a,b):
    # Positive scaling of the NEGATIVE rational Euclidean remainder.
    a = a[:]
    while a and len(a)>=len(b):
        k = len(a)-len(b)
        g = gcd(a[-1],b[-1])
        q, l = a[-1]//g, b[-1]//g
        if l<0:
            l,q = -l,-q
        a = [l*v for v in a]
        for j,v in enumerate(b):
            a[k+j] -= q*v
        while a and not a[-1]:
            a.pop()
    return primitive([-v for v in a])

def variations(signs):
    s = [v for v in signs if v]
    return sum((a>0)!=(b>0) for a,b in zip(s,s[1:]))

def sturm_sample(S):
    g = primitive(gamma(S))
    a,b = g,primitive([i*g[i] for i in range(1,len(g))])
    chain = [a]
    while b:
        chain.append(b)
        a,b = b,signed_rem(a,b)
    return (len(chain[-1])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in chain]),
            variations([p[0] for p in chain]))
'''
(work/"engine.py").write_text(src)
sys.path.insert(0,str(work))
import engine as e
assert e.prefix((2,2)) == [[1,10,1],[3,3],[0]]
print("arithmetic libraries", {s:ctypes.util.find_library(s) for s in ("flint","gmp")})
from sympy.external.gmpy import GROUND_TYPES
print("sympy ground",GROUND_TYPES,flush=True)
start = time.monotonic()
for R in range(4,33):
    count = e.first(R)
    if R == 4:
        import pickle
        rows = pickle.loads((work/"A04.pkl").read_bytes())
        w,i,S,E = next(rec for rec in rows if rec[1]==6)
        print("example", w,i,"even",E,"odd",[s-a for s,a in zip(S,E)],
              "sum",S,"gamma",e.gamma(S),"gcd_degree,V(-inf),V(0)",e.sturm_sample(S),flush=True)
    if R in (4,12,20,28,32):
        print("first through R", R, "elapsed", round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>235:
        break
if time.monotonic()-start<230:
    for a in range(2,25):
        e.second(a)
        if a in (2,8,16,24):
            print("second through a",a,"elapsed",round(time.monotonic()-start,2),flush=True)
        if time.monotonic()-start>245:
            break
print("saved batches",len(list(work.glob("A*.pkl"))),len(list(work.glob("B*.pkl"))),flush=True)
```
