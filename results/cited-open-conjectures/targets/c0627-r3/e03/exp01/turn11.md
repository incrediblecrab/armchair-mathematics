```python
import itertools as it
import math
from collections import Counter
import numpy as np

# Independent audit of the two delicate carry claims, without plane trades.
# K consists of indexed subsets of the singles of even size and parity sum 0.
# For m in K its divided carry is Q(m)+A*m, where Q is computed on the
# Boolean lift and A is an arbitrary 5-by-o binary matrix of indexed shifts.
def insert(B,v):
    while v:
        p = v.bit_length()-1
        if p not in B:
            B[p] = v
            return True
        v ^= B[p]
    return False

def independent(c):
    B = {}
    return all(insert(B,v) for v in c)

cols = np.array([c for c in it.permutations(range(1,16),4) if independent(c)],
                dtype=np.uint8)
linear = np.zeros((len(cols),16),dtype=np.uint8)
for j in range(4):
    z = 1 << j
    linear[:,z:2*z] = linear[:,:z] ^ cols[:,j,None]
aff = (linear[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(aff) == 322560
bit = np.array([1 << i for i in range(16)],dtype=np.uint16)
affbits = np.array([sum((((x&a).bit_count()^c)&1) << x for x in range(16))
                    for a in range(16) for c in (0,1)],dtype=np.uint16)

def images(g,U):
    v = np.zeros(len(g),dtype=np.uint16)
    for x in U:
        v |= bit[g[:,x]]
    return v

def supports(o):
    h = 32-o
    for d in range(h//2+1):
        seenD = set()
        for D in it.combinations(range(16),d):
            dm = sum(1 << x for x in D)
            if dm in seenD:
                continue
            v = images(aff,D)
            seenD.update(map(int,np.unique(v)))
            gd = aff[v == dm]
            seenS = set()
            for S in it.combinations(sorted(set(range(16))-set(D)),h-2*d):
                sm = sum(1 << x for x in S)
                if sm in seenS:
                    continue
                v = images(gd,S)
                seenS.update(map(int,np.unique(v)))
                gg = gd[v == sm]
                delta = np.unique(affbits & sm)
                seenB = set()
                B = sm
                while True:
                    if B not in seenB:
                        u = images(gg,[x for x in S if B >> x & 1])
                        orb = np.unique(u[:,None] ^ delta[None,:])
                        seenB.update(map(int,orb))
                        missing = set(D)|{x+16 for x in D}|{x+16*((B>>x)&1) for x in S}
                        yield tuple(x for x in range(32) if x not in missing), \
                              (len(aff)//len(gg))*len(orb)
                    if B == 0:
                        break
                    B = (B-1)&sm

def kernel(O):
    b,K = {},[]
    for i,x in enumerate(O):
        v,m = x|32,1 << i
        while v and (p := v.bit_length()-1) in b:
            a,r = b[p]
            v ^= a
            m ^= r
        if v:
            b[v.bit_length()-1] = v,m
        else:
            K.append(m)
    return K

planes = [(a,b) for a,b in it.combinations(range(1,32),2) if b < (a^b)]
assert len(planes) == 155
pop = np.array([x.bit_count() for x in range(1<<19)],dtype=np.uint8)

def fixed_weight(K,masks,l):
    words = np.zeros(1<<len(K),dtype=np.uint32)
    for j,k in enumerate(K):
        z = 1 << j
        words[z:2*z] = words[:z]^k
    M = words[pop[words]==l]
    Q = np.zeros(len(M),dtype=np.uint32)
    for j,p in enumerate(masks):
        c = pop[M&p]
        assert not np.any(c&1)
        Q |= ((c.astype(np.uint32)//2)&1)<<j
    # Eliminate m from [m | 1 | Q(m)]. The resulting six-bit rows span
    # W contained in span{(1,carry(m)): |m|=l}, for EVERY high-bit lift.
    B = {}
    for v in (M<<6)|32|Q:
        insert(B,int(v))
    W = [v for j,v in B.items() if j<6]
    directions = sum(j<5 for j in B)
    possible = tuple(sum(all(((u | (c<<5)) & v).bit_count()%2 == 0 for v in W)
                         for u in range(1,32)) for c in (0,1))
    return directions,possible

def walsh_bounds(K,O):
    # For q_D(m)=|m & D|/2 mod 2 on K, the polar form is the binary
    # dot product restricted to D. A rank-r quadratic on F2^k has all
    # Walsh coefficients of magnitude <=2^(k-r/2), even after arbitrary
    # affine perturbations. Fourier inversion on THREE bits lower-bounds
    # the number of blocks attaining ANY (length/2, normal carries) target.
    # This tests the same codimension-two lift condition as the degree-6
    # test but may provide positive witness counts rather than just existence.
    k = len(K)
    bounds = {}
    for a in range(32):
        for c in (0,1):
            if (a,c)==(0,0):
                continue
            D = sum((((x&a).bit_count()^c)&1)<<i for i,x in enumerate(O))
            assert all((m&D).bit_count()%2 == 0 for m in K)
            bas = {}
            for m in K:
                insert(bas,sum(((m&n&D).bit_count()%2)<<j for j,n in enumerate(K)))
            r = len(bas)
            assert r%2 == 0
            bounds[a,c] = 1 << (k-r//2)
    for a,b in planes:
        numer = (1<<k)-bounds[0,1]-sum(bounds[x,c] for x in (a,b,a^b) for c in (0,1))
        yield a,b,-((-numer)//8)

for o in (17,19):
    hist, walsh = Counter(), Counter()
    reps = 0
    worst = None
    for O,w in supports(o):
        reps += 1
        K = kernel(O)
        assert len(K) == o-6
        masks = [sum(((x>>j)&1)<<i for i,x in enumerate(O)) for j in range(5)]
        d12,p12 = fixed_weight(K,masks,12)
        d10,p10 = fixed_weight(K,masks,10)
        # A d-dimensional difference span requires at least d+1 carries.
        # p12[1]=0 means EVERY linear hyperplane is hit by 12-singles.
        assert d12>=2 and p12[1]==0
        if o==19:
            assert p10==(0,0)
            for a,b,lo in walsh_bounds(K,O):
                walsh[lo] += w
                if worst is None or lo<worst[0]:
                    worst = lo,O,a,b
        hist[d10,p10,d12,p12] += w
    assert sum(hist.values()) == math.comb(32,o)
    print("Singles",o,"orbits",reps,
          "(guaranteed direction rank, possible normals for constants 0/1) at 10 and 12:",
          sorted(hist.items()),flush=True)
    if walsh:
        assert sum(walsh.values())==155*math.comb(32,o)
        print("Codimension-two: universal count lower-bound range",min(walsh),max(walsh),
              "orientations with strictly positive lower bound",
              sum(w for lo,w in walsh.items() if lo>0),"of",sum(walsh.values()),
              "worst example (bound, singles, normals)",worst,flush=True)
```
