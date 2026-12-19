```python
import ctypes as ct
from ctypes.util import find_library
from functools import cache
from itertools import permutations
from time import monotonic

@cache
def moment(n):
    p = [1]
    for h in range(1, n+1):
        p = [h*x + (n+1-h)*y for x,y in zip(p+[0], [0]+p)]
    return p

def product(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out

def cofactor(u, v, i, j):
    return [x-y for x,y in zip(product(moment(u+i), moment(v+j)),
                                product(moment(u+j), moment(v+i)))]

def six_terms(u, v, w, k):
    terms = []
    for cols in permutations((u,v,w)):
        p = [1]+[0]*k
        for i,col in enumerate(cols):
            n = i+col
            for h in range(1,n+1):
                for j in range(k,0,-1):
                    p[j] = h*p[j] + (n+1-h)*p[j-1]
                p[0] *= h
        inversions = sum(cols[i]>cols[j] for i in range(3) for j in range(i+1,3))
        terms.append((-1)**inversions * p[k])
    return terms

lib = ct.CDLL(find_library("gmp"))
class Z(ct.Structure):
    _fields_ = [("alloc",ct.c_int),("size",ct.c_int),("limbs",ct.c_void_p)]
P = ct.POINTER(Z)
def bind(name, result, *args):
    f = getattr(lib,"__gmpz_"+name)
    f.argtypes, f.restype = args, result
    return f

init = bind("init",None,P)
clear = bind("clear",None,P)
load = bind("import",None,P,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_char_p)
mul = bind("mul",None,P,P,P)
submul = bind("submul",None,P,P,P)
addmul = bind("addmul",None,P,P,P)
add = bind("add",None,P,P,P)
sub = bind("sub",None,P,P,P)
band = bind("and",None,P,P,P)
cmpz = bind("cmp",ct.c_int,P,P)
shift = bind("mul_2exp",None,P,P,ct.c_ulong)
text = bind("get_str",ct.c_void_p,ct.c_void_p,ct.c_int,P)

def run(lo, hi):
    records = []
    for v in range(lo,hi+1):
        for u in range(v):
            A,B,C = (cofactor(u,v,i,j) for i,j in ((0,1),(0,2),(1,2)))
            den = [x+y for x,y in zip(A+[0],[0]+A)]
            assert min(A)>0 and min(B)>0 and min(C)>0
            Q = max((x+y-1)//y for x,y in zip(B,den))
            records.append((u,v,Q,A,B,C))

    W = max(Q-3 for u,v,Q,A,B,C in records)
    # Each absolute determinant coefficient is <= the sum of the six
    # unsigned products at 1; each first difference is <= twice this bound.
    bound = 6*(hi+3)**(2*(hi+2))*(W+3)**(W+2)
    width = ((2*bound+2).bit_length()+1+7)//8
    s = 8*width
    R, H = 1<<s, 1<<(s-1)
    assert H > 2*bound+1
    pool = []
    def new():
        x = Z()
        init(x)
        pool.append(x)
        return x
    def put(z,b):
        load(z,len(b),-1,1,0,0,b)
        return z
    def natural(x):
        return put(new(),x.to_bytes(max(1,(x.bit_length()+7)//8),"little"))
    def packed(p):
        return b"".join(x.to_bytes(width,"little") for x in p)

    M = [put(new(),packed(moment(n))) for n in range(W+3)]
    dmax = 2*hi-1+W+3
    bias, high = [], []
    ones = 0
    for d in range(dmax+1):
        ones = (ones<<s)+1
        bias.append(natural((H-1)*ones))
        high.append(natural(H*ones))
    a,b,c,z,tmp,diff = (new() for _ in range(6))
    def strictly_positive(x,d):
        # The low d+1 digits of x+bias have their high bits set
        # exactly where the corresponding signed coefficients are > 0.
        add(tmp,x,bias[d])
        band(tmp,tmp,high[d])
        return cmpz(tmp,high[d]) == 0

    minors = positions = nonincreasing = zeros = negatives = 0
    for u,v,Q,A,B,C in records:
        put(a,packed(A)); put(b,packed(B)); put(c,packed(C))
        for w in range(v+1,Q-2):
            D = u+v+w+3
            mul(z,a,M[w+2]); submul(z,b,M[w+1]); addmul(z,c,M[w])
            if not strictly_positive(z,D):
                buf = ct.create_string_buffer((D+2)*s//4+8)
                text(buf,16,z)
                biased = int(buf.value,16) + H*((R**(D+1)-1)//(R-1))
                for k in range(D+1):
                    coeff = ((biased >> (s*k)) & (R-1))-H
                    if coeff <= 0:
                        terms = six_terms(u,v,w,k)
                        assert sum(terms) == coeff
                        zeros += coeff == 0
                        negatives += coeff < 0
                        print("nonpositive: u,v,w,k,a-exp,b-exp,value,six terms",
                              u,v,w,k,D-k,k,coeff,terms,flush=True)
            shift(tmp,z,s); sub(diff,z,tmp)
            nonincreasing += not strictly_positive(diff,D//2)
            minors += 1
            positions += D+1
    for x in pool:
        clear(x)
    return (len(records),minors,positions,zeros,negatives,nonincreasing)

start = monotonic()
total = [0]*6
print("columns: pairs, finite minors, coefficient positions, zeros, negatives,"
      " minors failing strict increase to midpoint",flush=True)
for lo in range(1,65,8):
    hi = lo+7
    batch = run(lo,hi)
    total = [x+y for x,y in zip(total,batch)]
    print("v",lo,hi,batch,"cumulative",total,"seconds",round(monotonic()-start,1),flush=True)
assert total[:3] == [2080,92767,14736645]
print("smallest-column minor, low to high:",[sum(six_terms(0,1,2,k)) for k in range(7)])
```
