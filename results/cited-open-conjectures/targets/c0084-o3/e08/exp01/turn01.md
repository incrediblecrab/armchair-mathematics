```python
from itertools import permutations, product
from functools import reduce
from operator import or_
from time import monotonic

# Alcoves are encoded by the image of O/8, scaled by 8.
O = (3, 2, 1)
ROOT = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,-1,0),
        (1,0,1), (1,0,-1), (0,1,1), (0,1,-1))
COR = [tuple((2 if sum(t*t for t in a) == 1 else 1)*v for v in a)
       for a in ROOT]

def length(p):
    x,y,z = p
    return sum(abs(v//8) for v in (x,y,z,x+y,x-y,x+z,x-z,y+z,y-z))

def simple(i,p):
    x,y,z = p
    return ((8-y,8-x,z), (y,x,z), (x,z,y), (x,y,-z))[i]

def word(p):
    out = []
    while p != O:
        h = length(p)
        i = next(i for i in range(4) if length(simple(i,p)) == h-1)
        out.append(i)
        p = simple(i,p)
    return tuple(out)

def subwords(wd):
    S = {O}
    for i in reversed(wd):
        S |= {simple(i,p) for p in S}
    return S

def orbit(p):
    return {tuple(s*v for s,v in zip(sign,u))
            for u in permutations(p) for sign in product((-1,1),repeat=3)}

OFF = orbit(O)

def downward(p):
    x,y,z = p
    for (a,b,c),(A,B,C) in zip(ROOT,COR):
        v = a*x+b*y+c*z
        h = v//8
        # Exactly the affine mirrors separating this alcove from the base.
        for k in range(min(h,0)+1,max(h,0)+1):
            t = 8*k-v
            yield (x+t*A,y+t*B,z+t*C)

def certificate(x,z,w):
    # Rebuild I_w directly; identify neighbors by testing pairs of points,
    # independently of the separating-mirror enumeration used in the search.
    S = subwords(word(w))
    def adjacent(p,q):
        changed = [i for i in range(3) if p[i] != q[i]]
        if len(changed) == 1:
            i, = changed
            return (p[i]+q[i]) % 16 == 0
        if len(changed) == 2:
            i,j = changed
            return any(q[j]-p[j] == s*(q[i]-p[i]) and
                       (q[i]+s*p[j]) % 8 == 0 for s in (-1,1))
        return False
    def neighbors(p):
        return [q for q in S if adjacent(p,q)]
    def wd(p):
        return ''.join(map(str,word(p))) or 'e'
    assert z in S and x in subwords(word(z))
    N = neighbors(x)
    ups = sorted((length(y),wd(y),len(neighbors(y))) for y in N
                 if length(y) > length(x))
    dz = len(neighbors(z))
    assert len(N) == length(w) and all(d == length(w) for _,_,d in ups)
    assert dz > length(w)
    print("CERTIFICATE", {"x":wd(x),"z":wd(z),"w":wd(w),"ell_w":length(w),
          "interval_size":len(S),"d_x":len(N),"d_z":dz,
          "all_upward_neighbors_(length,word,degree)":ups}, flush=True)

def union_at(values, indices):
    return reduce(or_,map(values.__getitem__,indices),0)

def parameter(lam):
    translations = orbit(lam)
    tops = {(8*a+x,8*b+y,8*c+z) for a,b,c in translations for x,y,z in OFF}
    H = tuple(-8*a-x for a,x in zip(lam,O))
    points = sorted(subwords(word(H)),key=lambda p:(length(p),p))
    idx = {p:i for i,p in enumerate(points)}
    n = len(points)
    ell = list(map(length,points))
    assert H == points[-1] and tops <= idx.keys()
    assert ell[-1] == 5*lam[0]+3*lam[1]+lam[2]+9
    targets = sorted(idx[p] for p in tops)
    up = [[] for _ in points]
    cover = [[] for _ in points]
    for j,p in enumerate(points):
        lower = [idx[q] for q in downward(p)]
        assert len(set(lower)) == len(lower) == ell[j]
        for i in lower:
            assert ell[i] < ell[j]
            up[i].append(j)
            if ell[i]+1 == ell[j]:
                cover[i].append(j)

    # Pack independent tops into integer lanes. Membership is a 0/1 per
    # lane; summing neighbor memberships gives all degrees without carries.
    shift = (max(map(len,up))+ell[-1]+1).bit_length()
    stride = shift+1
    half = 1 << shift
    stats = [len(tops),0,0,0,0,0,0]
    for start in range(0,len(targets),256):
        block = targets[start:start+256]
        one = ((1 << (stride*len(block)))-1)//((1 << stride)-1)
        bias = sum((half-ell[j]) << (stride*k) for k,j in enumerate(block))
        offset = [bias+h*one for h in range(ell[-1]+1)]
        member = [0]*n
        pos = [0]*n
        above = [0]*n
        any_detected = 0
        for k,j in enumerate(block):
            member[j] = 1 << (stride*k)
        for i in range(block[-1],-1,-1):
            cv,nb = cover[i],up[i]
            m = member[i] | union_at(member,cv)
            if not m:
                continue
            member[i] = m
            # d_w(i) = ell(i) + number of upward neighbors in I_w.
            packed = offset[ell[i]] + sum(map(member.__getitem__,nb))
            assert ((packed >> shift) & m) == m
            p = ((packed-one) >> shift) & m
            pos[i] = p
            zero = m ^ p
            # Independent order test: propagate positivity down covers.
            above[i] = p | union_at(above,cv)
            below = zero & above[i]
            direct = (zero & union_at(pos,nb)) if zero else 0
            assert not (direct & ~below)
            missed = below & ~direct
            if missed:
                flag = missed & -missed
                w = points[block[(flag.bit_length()-1)//stride]]
                j = i
                while not (pos[j] & flag):
                    j = next(y for y in cover[j] if above[y] & flag)
                certificate(points[i],points[j],w)
                raise SystemExit
            any_detected |= direct
            stats[1] += m.bit_count()
            stats[2] += zero.bit_count()
            stats[3] += below.bit_count()
            stats[4] += direct.bit_count()
            if direct:
                stats[5] += (direct & ~union_at(pos,cv)).bit_count()
        stats[6] += any_detected.bit_count()
    return stats

def shells(first,last):
    cumulative = [0]*7
    print("columns: tops, interval incidences, zeros, zeros below positivity,"
          " zeros with positive neighbor, zeros needing a noncover,"
          " tops with detected zeros",flush=True)
    for a in range(first,last+1):
        tic = monotonic()
        shell = [0]*7
        for b in range(a+1):
            for c in range(b+1):
                if (a+b+c)%2:
                    continue
                lam = (a,b,c)
                s = parameter(lam)
                shell = [u+v for u,v in zip(shell,s)]
                print(lam,s,flush=True)
        cumulative = [u+v for u,v in zip(cumulative,shell)]
        if first == 0:
            assert cumulative[0] == 48*((2*a+1)**3+(-1)**a)//2
        print("EXHAUSTED",a,"shell",shell,"run total",cumulative,
              "shell seconds",round(monotonic()-tic,2),flush=True)

shells(0,4)
```
