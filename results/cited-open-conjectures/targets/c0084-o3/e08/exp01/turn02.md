```python
from itertools import permutations, product
from functools import reduce
from operator import or_
from collections import Counter
from time import monotonic

O = (3, 2, 1)
def s(i,p):
    x,y,z = p
    if i == 0: return (8-y,8-x,z)
    if i == 1: return (y,x,z)
    if i == 2: return (x,z,y)
    return (x,y,-z)

def length(p):
    x,y,z = p
    return sum(abs(t//8) for t in (x,y,z,x+y,x-y,x+z,x-z,y+z,y-z))

def word(p):
    out = []
    while p != O:
        h = length(p)
        i = next(i for i in range(4) if length(s(i,p)) < h)
        out.append(i)
        p = s(i,p)
    return tuple(out)

def subwords(wd):
    S = {O}
    for i in reversed(wd):
        S |= {s(i,p) for p in S}
    return S

def orbit(p):
    return {tuple(a*b for a,b in zip(u,v)) for u in permutations(p)
            for v in product((-1,1), repeat=3)}

F = orbit(O)
R = ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),
     (1,0,1),(1,0,-1),(0,1,1),(0,1,-1))
RC = [(a,tuple(t*(2 if sum(v*v for v in a)==1 else 1) for t in a)) for a in R]

def lower(p):
    x,y,z = p
    for (a,b,c),(A,B,C) in RC:
        v = a*x+b*y+c*z
        h = v//8
        for k in range(min(0,h)+1,max(0,h)+1):
            t = 8*k-v
            yield x+t*A,y+t*B,z+t*C

def text(p):
    return ''.join(map(str,word(p))) or 'e'

def certify(x,z,w):
    S = subwords(word(w))
    assert x in subwords(word(z)) and z in S
    def adj(p,q):
        ch = [i for i in range(3) if p[i] != q[i]]
        if len(ch) == 1: return (p[ch[0]]+q[ch[0]])%16 == 0
        if len(ch) != 2: return False
        i,j = ch
        return any(q[j]-p[j] == sign*(q[i]-p[i]) and
                   (q[i]+sign*p[j])%8 == 0 for sign in (-1,1))
    def N(p): return [q for q in S if adj(p,q)]
    nx = N(x)
    ups = sorted((length(y),text(y),len(N(y))) for y in nx if length(y)>length(x))
    dz,L = len(N(z)),length(w)
    assert len(nx) == L and dz > L and all(d==L for _,_,d in ups)
    print("HIT: words x,z,w",text(x),text(z),text(w),
          "ell(w), |I_w|, d(x), d(z)",L,len(S),len(nx),dz,
          "all up-neighbors (length,word,degree)",ups,flush=True)
    raise SystemExit

def join(arr,ids): return reduce(or_,map(arr.__getitem__,ids),0)

def run(lam):
    H = tuple(-8*a-b for a,b in zip(lam,O))
    pts = sorted(subwords(word(H)),key=lambda p:(length(p),p))
    idx = {p:i for i,p in enumerate(pts)}
    ell = list(map(length,pts))
    tops = sorted(idx[8*a+x,8*b+y,8*c+z] for a,b,c in orbit(lam) for x,y,z in F)
    assert pts[-1]==H and len(tops)==len(set(tops))
    n = len(pts)
    up = [[] for _ in pts]
    cov = [[] for _ in pts]
    for j,p in enumerate(pts):
        for q in lower(p):
            i = idx[q]
            up[i].append(j)
            if ell[i]+1 == ell[j]: cov[i].append(j)
    assert sum(map(len,up)) == sum(ell)
    shift = (max(map(len,up))+ell[-1]+1).bit_length()
    stride = shift+1
    half = 1<<shift
    hist = Counter()
    stats = [len(tops),0,0,0,0]
    for start in range(0,len(tops),256):
        block = tops[start:start+256]
        one = ((1<<(stride*len(block)))-1)//((1<<stride)-1)
        bias = sum((half-ell[j])<<(stride*k) for k,j in enumerate(block))
        offset = [bias+h*one for h in range(ell[-1]+1)]
        m,p,A = [0]*n,[0]*n,[0]*n
        detected_tops = 0
        for k,j in enumerate(block): m[j] = 1<<(stride*k)
        for i in range(block[-1],-1,-1):
            cv,nb = cov[i],up[i]
            mi = m[i] | join(m,cv)
            if not mi: continue
            m[i] = mi
            packed = offset[ell[i]] + sum(map(m.__getitem__,nb))
            assert ((packed>>shift)&mi) == mi
            pi = ((packed-one)>>shift)&mi
            p[i] = pi
            zero = mi ^ pi
            A[i] = pi | join(A,cv)
            below = zero & A[i]
            direct = zero & join(p,nb) if zero else 0
            if below != direct:
                assert not (direct & ~below)
                missed = below & ~direct
                bit = missed & -missed
                w = pts[block[(bit.bit_length()-1)//stride]]
                j = i
                while not (p[j]&bit):
                    j = next(y for y in cov[j] if A[y]&bit)
                certify(pts[i],pts[j],w)
            if direct:
                detected_tops |= direct
                d1 = direct & join(p,cv)
                hist[1] += d1.bit_count()
                rem = direct ^ d1
                if rem:
                    # nb was filled in order of increasing length; record the
                    # smallest rise to any positive neighbor, once per lane.
                    for j in nb:
                        hit = rem & p[j]
                        if hit:
                            hist[ell[j]-ell[i]] += hit.bit_count()
                            rem ^= hit
                            if not rem: break
                    assert not rem
            stats[1] += mi.bit_count()
            stats[2] += zero.bit_count()
            stats[3] += below.bit_count()
        stats[4] += detected_tops.bit_count()
    assert sum(hist.values()) == stats[3]
    return stats,hist

total = [0]*5
all_rises = Counter()
for a in range(8):
    tic = monotonic()
    sh = [0]*5
    rh = Counter()
    for b in range(a+1):
        for c in range(b+1):
            if (a+b+c)%2: continue
            vals,rises = run((a,b,c))
            sh = [x+y for x,y in zip(sh,vals)]
            rh.update(rises)
    total = [x+y for x,y in zip(total,sh)]
    all_rises.update(rh)
    assert total[0] == 48*((2*a+1)**3+(-1)**a)//2
    if a==4:
        assert total == [17520,86221799,13337323,384040,5349]
    print("EXHAUSTED radius",a,
          "cumulative [tops, incidences, zeros, zeros below positivity, tops with such zeros]",
          total,"minimum positive-neighbor rise histogram",dict(sorted(all_rises.items())),
          "shell seconds",round(monotonic()-tic,2),flush=True)
```
