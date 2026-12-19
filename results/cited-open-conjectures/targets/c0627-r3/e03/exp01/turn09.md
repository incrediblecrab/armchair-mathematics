```python
import itertools as it
import math
from collections import Counter
import numpy as np

# 31 odd classes: the previous five-deletion test allowed 32 unrelated
# square coefficients. Here there are exactly TWO actual pairs. Translate
# the missing odd residue to 0; GL(5,2) has four unordered pair-site types.
steps = [1 << (2*j) for j in range(5)]
lin = {(v,p): [(sum(1 << a for a in range(1024)
                     if ((a >> (2*j)) & 3) < 4-p), p*steps[j])
               for j in range(5) if v >> j & 1]
       for v in range(32) for p in (1,2)}

def factor(f,v,p=1):
    g = f
    for m,s in lin[v,p]:
        g ^= (f&m) << s
    return g

total = 0
for x,y,w in [(0,0,1),(0,1,31),(1,1,31),(1,2,465)]:
    O = tuple(range(1,32))
    f = factor(factor(1,x,2),y,2)
    for v in O:
        f = factor(f,v)
    for I in it.combinations(O,5):
        h = f
        for v in I:
            h = factor(factor(h,v),v,2)
        if h >> 1023:
            T = [v for v in O if v not in I]+[x,x,y,y]
            assert len(T) == 30
            h = 1
            for v in T:
                h = factor(h,v)
            assert h >> 1023 == 1
            # Verify parity independently by literal indexed integer DP
            # for the canonical lift. The top-degree identity transfers
            # this discrepancy to EVERY choice of the high bits.
            D = np.zeros((21,4,4,4,4,4),dtype=np.int64)
            D[(0,)*6] = 1
            for i,v in enumerate(T):
                k = min(i+1,20)
                D[1:k+1] += np.roll(D[:k],tuple((v>>j)&1 for j in range(5)),
                                     axis=(1,2,3,4,5))
            n4,n20 = (int(D[(k,0,0,0,0,0)]) for k in (4,20))
            assert (n4 ^ n20)&1
            print("31 odd: pair sites, labelled weight, deleted single residues, canonical N4,N20:",
                  (x,y),32*w,I,n4,n20,flush=True)
            total += 32*w
            break
    else:
        print("31 odd: unresolved pair sites",x,y,flush=True)
print("31-odd parity tables excluded:",total,"of",32*math.comb(33,2),flush=True)

# Remaining 19-single, 8-pair exceptional case: divided pair sums B form
# an affine 3-flat H+c in F2^5. Every odd j=1,3,5,7 layer fills H+c.
# It suffices to find l=2 mod 4 singles with zero parity and prescribed
# divided carry modulo H: l is necessarily 6,10,14,18 (not 2 because
# the singles have distinct residues). Then (20-l)/2 is 7,5,3,1.
#
# On the binary code C={I: |I| even, xor(O[I])=0}, let q0=|I|/2 mod 2,
# and qa=number of selected singles with a.O[i]=1, divided by 2 mod 2.
# For any lift, each actual mod-4 normal-coordinate carry is qa plus an
# arbitrary linear form on C. For independent normals a,b of H, a
# desired witness has indicator q0*(1+qa+linear+constant)*
# (1+qb+linear+constant). Its degree-six part is independent of every
# lift and constant. Compute it exactly in algebraic normal form.
# qa differs from sum a_j*q_ej by at most a linear form on C, so all
# 155 normal planes can be tested using ten products q0*q_ei*q_ej.
def independent(c):
    B = {}
    for x in c:
        while x and x.bit_length() in B:
            x ^= B[x.bit_length()]
        if not x:
            return False
        B[x.bit_length()] = x
    return True

cols = np.array([c for c in it.permutations(range(1,16),4) if independent(c)],
                dtype=np.uint8)
linear = np.zeros((len(cols),16),dtype=np.uint8)
for j in range(4):
    k = 1 << j
    linear[:,k:2*k] = linear[:,:k] ^ cols[:,j,None]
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

def supports19():
    for d in range(7):
        seenD = set()
        for D in it.combinations(range(16),d):
            dm = sum(1 << x for x in D)
            if dm in seenD:
                continue
            v = images(aff,D)
            seenD.update(map(int,np.unique(v)))
            gd = aff[v == dm]
            seenS = set()
            for S in it.combinations(sorted(set(range(16))-set(D)),13-2*d):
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
    basis,K = {},[]
    for i,x in enumerate(O):
        v,m = x|32,1 << i
        while v and (p := v.bit_length()-1) in basis:
            u,r = basis[p]
            v ^= u
            m ^= r
        if v:
            basis[v.bit_length()-1] = v,m
        else:
            K.append(m)
    return K

ij = list(it.combinations(range(5),2))
normal = {}
for a,b in it.combinations(range(1,32),2):
    if b > a^b:
        continue
    mask = sum(((((a>>i)&(b>>j))^((b>>i)&(a>>j)))&1) << t
               for t,(i,j) in enumerate(ij))
    normal[mask] = a,b
assert len(normal) == 155
pop = np.array([x.bit_count() for x in range(1<<19)],dtype=np.uint8)
q = (pop//2)&1
masks = np.array(list(normal),dtype=np.uint16)

def obstruction(O):
    K = kernel(O)
    words = np.zeros(1 << len(K),dtype=np.uint32)
    for j,k in enumerate(K):
        z = 1 << j
        words[z:2*z] = words[:z]^k
    assert np.all((pop[words]&1) == 0)
    Q = []
    for j in range(5):
        p = sum(((x>>j)&1) << i for i,x in enumerate(O))
        assert np.all((pop[words&p]&1) == 0)
        Q.append(q[words&p].astype(np.uint16))
    F = np.zeros(len(words),dtype=np.uint16)
    for t,(i,j) in enumerate(ij):
        F |= (Q[i]&Q[j]) << t
    F *= q[words]
    for j in range(len(K)):
        z = 1 << j
        f = F.reshape(-1,2*z)
        f[:,z:] ^= f[:,:z]
    degrees = pop[:len(words)]
    assert not np.any(F[degrees>6])
    rows = np.unique(F[degrees==6])
    ineffective = masks[np.all((pop[rows[:,None]&masks[None,:]]&1)==0,axis=0)]
    return [normal[int(m)] for m in ineffective]

hist = Counter()
reps = weighted_bad = 0
examples = []
for O,w in supports19():
    bad = obstruction(O)
    reps += 1
    hist[len(bad)] += w
    weighted_bad += w*len(bad)
    if bad and len(examples)<5:
        examples.append((O,w,bad[:4]))
assert reps == 180 and sum(hist.values()) == math.comb(32,19)
print("19 singles, 3-flat pairs: labelled supports by number of unresolved normal planes:",
      sorted(hist.items()),"unresolved orientations",weighted_bad,"of",155*sum(hist.values()),
      "examples",examples,flush=True)
```
