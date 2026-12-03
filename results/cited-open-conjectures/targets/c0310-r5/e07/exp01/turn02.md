```python
from itertools import combinations, permutations
from math import prod
from time import monotonic
import ctypes as ct
from ctypes.util import find_library

started = monotonic()
rows = range(4)
small_width = 66
B = 1 << (8 * small_width)
half = B // 2
assert half > 6 * 36**99
bias = [half]
for _ in range(99):
    bias.append(bias[-1]*B + half)

def coefficients(value, degree, width, offset, midpoint):
    raw = (value + offset).to_bytes((degree+1)*width, "little")
    return [int.from_bytes(raw[i:i+width], "little") - midpoint
            for i in range(0, len(raw), width)]

m = [prod(h + (n+1-h)*B for h in range(1, n+1)) for n in range(36)]
pairs = {(u,v,a,b): m[u+a]*m[v+b] - m[u+b]*m[v+a]
         for u,v in combinations(range(32), 2)
         for a,b in combinations(rows, 2)}

def cofactors(u, v, w):
    A = []
    for j in rows:
        a,b,c = (r for r in rows if r != j)
        d = u+v+w+6-j
        value = (pairs[u,v,a,b]*m[w+c] - pairs[u,v,a,c]*m[w+b]
                 + pairs[u,v,b,c]*m[w+a])
        p = coefficients(value, d, small_width, bias[d], half)
        assert min(p) > 0 and p == p[::-1]
        A.append(p)
    def threshold(j):
        den = [x+y for x,y in zip([0]+A[j], A[j]+[0])]
        assert len(den) == len(A[j-1])
        return max((x+y-1)//y for x,y in zip(A[j-1], den))
    return A, max(threshold(1)-1, threshold(3)-3)

def moment(n):
    p = [1]
    for h in range(1, n+1):
        q = n+1-h
        p = ([h*p[0]] + [h*p[i]+q*p[i-1] for i in range(1,len(p))]
             + [q*p[-1]])
    return p

def independent_leibniz(cols, k):
    total = 0
    for perm in permutations(rows):
        p = [1] + [0]*k
        for i,j in enumerate(perm):
            n = i + cols[j]
            for h in range(1,n+1):
                for e in range(k,0,-1):
                    p[e] = h*p[e] + (n+1-h)*p[e-1]
                p[0] *= h
        inversions = sum(perm[i] > perm[j] for i,j in combinations(rows,2))
        total += (-1)**inversions * p[k]
    return total

lib = ct.CDLL(find_library("gmp"))
class MPZ(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
P = ct.POINTER(MPZ)
S = ct.c_size_t
I = ct.c_int
def bind(name, result, *args):
    f = getattr(lib, "__gmpz_" + name)
    f.argtypes, f.restype = args, result
    return f
init = bind("init", None, P)
clear = bind("clear", None, P)
load = bind("import", None, P,S,I,S,I,S,ct.c_char_p)
dump = bind("export", ct.c_void_p, ct.c_void_p,ct.POINTER(S),I,S,I,S,P)
mul = bind("mul", None, P,P,P)
add = bind("add", None, P,P,P)
addmul = bind("addmul", None, P,P,P)
submul = bind("submul", None, P,P,P)

def pack(p, width):
    return b"".join(x.to_bytes(width, "little") for x in p)

def put(x, raw):
    load(x, len(raw), -1, 1, -1, 0, raw)

def new(raw=None):
    x = MPZ()
    init(x)
    if raw is not None:
        put(x,raw)
    return x

moments = [moment(n) for n in range(134)]
ntriples = nminors = npositions = nincreasing = 0
smallest = None
for w in range(2,33):
    group = []
    for u,v in combinations(range(w),2):
        A,Z = cofactors(u,v,w)
        group.append((u,v,A,Z))
    zmax = max(rec[3] for rec in group)
    dmax = max(u+v+w+6+Z for u,v,A,Z in group)

    # At t=1 each moment equals (n+1)^n. This bounds the sum
    # of absolute Leibniz summands at every individual coefficient.
    bound = 24*(w+4)**(3*w+3)*(zmax+4)**(zmax+3)
    W = 8*((bound.bit_length()+1+63)//64)
    H = 1 << (8*W-1)
    assert H > bound and zmax+3 < len(moments)
    M = [new(pack(p,W)) for p in moments[:zmax+4]]
    offsets = [new(H.to_bytes(W,"little")*(d+1)) for d in range(dmax+1)]
    C = [new() for _ in rows]
    out = new()
    buffer = ct.create_string_buffer((dmax+1)*W)
    words = S()
    countptr = ct.byref(words)
    for u,v,A,Z in group:
        ntriples += 1
        for c,p in zip(C,A):
            put(c,pack(p,W))
        for z in range(w+1,Z+1):
            d = u+v+w+z+6
            mul(out,C[3],M[z+3])
            submul(out,C[2],M[z+2])
            addmul(out,C[1],M[z+1])
            submul(out,C[0],M[z])
            add(out,out,offsets[d])
            assert out.size > 0
            dump(buffer,countptr,-1,W,-1,0,out)
            assert words.value == d+1
            raw = ct.string_at(buffer,(d+1)*W)
            p = [int.from_bytes(raw[i:i+W],"little")-H
                 for i in range(0,len(raw),W)]
            assert p == p[::-1]
            least = min(p)
            if least <= 0:
                k = p.index(least)
                cols = (u,v,w,z)
                check = independent_leibniz(cols,k)
                assert check == p[k]
                print("Independent 24-term certificate: I=(0,1,2,3), J=",cols,
                      "D=",d,"k=",k,"signed coefficient=",check, flush=True)
                if check < 0:
                    raise SystemExit
            if smallest is None or least < smallest[0]:
                smallest = (least,(u,v,w,z),p.index(least))
            nincreasing += all(p[i] < p[i+1] for i in range(d//2))
            nminors += 1
            npositions += d+1
            if (u,v,w,z) == (0,1,2,3):
                print("First minor, coefficients in ascending order:",p,flush=True)
    for x in M+offsets+C+[out]:
        clear(x)
    if w % 4 == 0 or w >= 28:
        print("completed through w =",w,"cumulative triples/minors/positions:",
              ntriples,nminors,npositions,"seconds:",round(monotonic()-started,1),flush=True)
    if monotonic()-started > 240 and w < 32:
        print("Resume at w =",w+1,"strictly increasing to midpoint:",nincreasing,
              "smallest:",smallest,flush=True)
        break
else:
    assert (ntriples,nminors,npositions) == (5456,244806,27715888)
    print("Complete. Triples, minors, positions:",ntriples,nminors,npositions)
    print("Smallest coefficient, columns, k:",smallest)
    print("Finite minors strictly increasing to midpoint:",nincreasing)
```
