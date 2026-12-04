```python
import itertools as it
import math
from collections import Counter, defaultdict
import numpy as np

# Test the residual 9- and 8-pair profiles from turn 6, independently of
# the first four even shifts. In a parity plane {a,b,c,d}, a+b=c+d=y
# (binary addition). Completing either pair with the SAME l-2 singles
# gives two parity-zero l-subsets. Their divided sum difference is d_y.
# For different partitions y,z of this plane, d_y+d_z=y+z, regardless
# of the lifts. Thus three completable partitions force >=3 distinct
# carries. If every carry lies outside a pair layer filling a hyperplane
# H, then all d_y lie in H and so do all the differences y+z.
def insert(b,x):
    while x:
        p = x.bit_length()-1
        if p not in b:
            b[p] = x
            return
        x ^= b[p]

cols = []
for c in it.permutations(range(1,16),4):
    b = {}
    for x in c:
        insert(b,x)
    if len(b) == 4:
        cols.append(c)
cols = np.array(cols,dtype=np.uint8)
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

def odd_supports(o):
    # Stabilize the last-axis direction; classify double and single sites
    # under AGL(4,2), then the last bits under the site stabilizer and all
    # last-coordinate affine shears. These are actual affine maps of F2^5;
    # every such map lifts to an invertible affine map of C4^5.
    for d in range(max(0,o-16),o//2+1):
        seenD = set()
        for D in it.combinations(range(16),d):
            dm = sum(1 << x for x in D)
            if dm in seenD:
                continue
            v = images(aff,D)
            seenD.update(map(int,np.unique(v)))
            gd = aff[v == dm]
            seenS = set()
            for S in it.combinations(sorted(set(range(16))-set(D)),o-2*d):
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
                        O = tuple(sorted(tuple(D)+tuple(x+16 for x in D)+
                                         tuple(x+16*((B>>x)&1) for x in S)))
                        yield O,(len(aff)//len(gg))*len(orb)
                    if B == 0:
                        break
                    B = (B-1)&sm

lut = [[[sum(1 << ((8*j+k)^x) for k in range(8) if b>>k&1)
         for b in range(256)] for j in range(4)] for x in range(32)]
def sumlayers(R,h):
    a = [1]+[0]*h
    for i,x in enumerate(R):
        p,q,r,s = lut[x]
        for j in range(min(i+1,h),0,-1):
            v = a[j-1]
            a[j] |= p[v&255] | q[(v>>8)&255] | r[(v>>16)&255] | s[v>>24]
    return a

def profile(O):
    W = {10:{},12:{}}
    three = False
    os = set(O)
    ox = 0
    for x in O:
        ox ^= x
    for a,b,c in it.combinations(O,3):
        d = a^b^c
        if d <= c or d not in os:
            continue
        R = os-{a,b,c,d}
        # Use the complement inside R, whose xor is ox (the plane xor is 0).
        k = {l:len(R)-(l-2) for l in W}
        dp = sumlayers(R,max(k.values()))
        for l in W:
            yy = [y for y in (a^b,a^c,a^d) if dp[k[l]] >> (ox^y) & 1]
            for y,z in it.combinations(yy,2):
                insert(W[l],y^z)
            if l == 12 and len(yy) == 3:
                three = True
        if three and all(len(v) == 5 for v in W.values()):
            break
    return W,three

def hyperplane_conflict(O,normal,l):
    # Full pair layer is an affine hyperplane; its complement is the other
    # coset. Try both cosets unless l is divisible by 4 and the pair layer
    # is LINEAR (here l=12 uses 4 pairs). At l=10 the odd pair layer can
    # be either coset, and translation of singles may switch the RHS.
    # Return which constant avoidance parities are actually feasible.
    plane = sum(((x&normal).bit_count()%2) << i for i,x in enumerate(O))
    candidates = (1,) if l%4 == 0 else (0,1)
    bases = {c:{} for c in candidates}
    for I in it.combinations(range(len(O)),l):
        x = m = 0
        for i in I:
            x ^= O[i]
            m |= 1 << i
        if x:
            continue
        for c,B in list(bases.items()):
            v,e = m,c ^ (((plane&m).bit_count()//2)&1)
            while v and (p := v.bit_length()-1) in B:
                a,f = B[p]
                v ^= a
                e ^= f
            if v:
                B[v.bit_length()-1] = v,e
            elif e:
                del bases[c]
        if not bases:
            break
    return tuple(bases)

for o in (17,19):
    hist, unresolved, examples = Counter(), Counter(), {}
    reps = 0
    for O,w in odd_supports(o):
        reps += 1
        W,three = profile(O)
        hist[(len(W[10]),len(W[12]),three)] += w
        if not three:
            unresolved["ambient one/two-hole plane test"] += w
            examples.setdefault("ambient",O)
        # 9 pairs, dim=4: the 4- and 5-pair layers are both full in
        # their cosets. 8 pairs, dim=4: at least one of them is full.
        checks = (12,) if o == 17 else (10,12)
        for l in checks:
            if len(W[l]) == 5:
                continue
            for normal in range(1,32):
                if any((v&normal).bit_count()%2 for v in W[l].values()):
                    continue
                feasible = hyperplane_conflict(O,normal,l)
                if feasible:
                    unresolved[("dim4",l)] += w
                    examples.setdefault(("dim4",l),(O,normal,feasible))
                    break
    assert sum(hist.values()) == math.comb(32,o)
    print("Distinct singles",o,"direction-stabilizer orbits",reps,
          "labelled supports by (trade rank l=10, trade rank l=12, three l=12 partitions):",
          sorted(hist.items()),flush=True)
    print("Residual tests not discharged (labelled singles; no orbit weight for relative orientation):",
          dict(unresolved),"examples",examples,flush=True)
```
