```python
from itertools import combinations, permutations
from fractions import Fraction
from collections import Counter
import random
import numpy as np
from scipy.sparse import csr_matrix

# Sufficient weighted-flag lemma: fix a global cut j, and let
# b(F) = B_{j-rk F}([F,1])/|mu(F,1)|. If b decreases under every
# single-element contraction below j, averaging b over rank-i flats
# with weights |mu(0,F)mu(F,1)| proves the proposed pair inequality.
def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m -= v

def spaces(r):
    level = {1}  # Here bit a denotes vector a, including vector zero.
    out = []
    for k in range(r+1):
        out.append(sorted(x>>1 for x in level))  # Drop zero for NumPy.
        new = set()
        for w in level:
            rem = ((1<<(1<<r))-1) ^ w
            el = tuple(bits(w))
            while rem:
                a = (rem & -rem).bit_length()-1
                u = w | sum(1<<(a^x) for x in el)
                new.add(u)
                rem &= ~u
        level = new
    return out

class Geometry:
    def __init__(self,r):
        self.r = r
        self.sp = sp = spaces(r)
        self.z,self.cover,self.coc = {},{},{}
        for b in range(1,r+1):
            for a in range(b):
                aa,bb = [],[]
                starts,coc = [],[]
                for h,y in enumerate(sp[b]):
                    if a==b-1:
                        starts.append(len(coc))
                    for f,x in enumerate(sp[a]):
                        if x & y == x:
                            aa.append(f)
                            bb.append(h)
                            if a==b-1:
                                coc.append(y^x)
                v = np.ones(len(aa),dtype=np.int64)
                self.z[a,b] = csr_matrix((v,(aa,bb)),shape=(len(sp[a]),len(sp[b])))
                if a==b-1:
                    self.cover[a] = (np.array(aa),np.array(bb))
                    self.coc[b] = (np.array(starts),np.array(coc,dtype=np.int64))

    def test(self,E,desc,record):
        r,z = self.r,self.z
        active = [np.array([True])]
        for b in range(1,r+1):
            start,coc = self.coc[b]
            active.append(np.logical_and.reduceat((coc & E)!=0,start))
        if not active[-1][0]:
            return
        up = [None]*(r+1)
        down = [np.ones(1,dtype=np.int64)]
        up[r] = down[0]
        for a in reversed(range(r)):
            up[a] = active[a]*sum((-1)**(b-a+1)*(z[a,b]@up[b]) for b in range(a+1,r+1))
        for b in range(1,r+1):
            down.append(active[b]*sum((-1)**(b-a+1)*(z[a,b].T@down[a]) for a in range(b)))
        A = int(up[0][0])
        assert A==down[-1][0] and A>0
        B = [int(x@y) for x,y in zip(up,down)]
        pairs,g2 = {},0
        for j in range(3,r-1):
            S = [None]*j+[up[j]]
            for a in reversed(range(j)):
                S[a] = active[a]*sum((-1)**(b-a+1)*(z[a,b]@S[b]) for b in range(a+1,j+1))
            assert S[0][0]==B[j]
            for i in range(1,j-1):
                Bij = int(down[i]@S[i])
                m = B[i]*B[j]-A*Bij
                pairs[i,j] = m
                g2 += Bij-B[i]-B[j]+A
                # Negative individual flat contributions can be hidden in the sum.
                gap = B[j]*up[i]-A*S[i]
                ix = np.flatnonzero(active[i] & (gap<0))
                record["pointwise trials"] += int(active[i].sum())
                if len(ix):
                    ix0 = int(ix[np.argmin(gap[ix])])
                    w = self.sp[i][ix0]
                    failure = (E.bit_count(),E,i,j,w,desc,A,B[i],B[j],Bij,m,
                               int(up[i][ix0]),int(S[i][ix0]),
                               int(down[i][ix0]),int(down[i]@np.minimum(0,gap)))
                    if "flat witness" not in record or failure < record["flat witness"]:
                        record["flat witness"] = failure
                    record["pointwise violations"] += len(ix)
            for a in range(j-1):
                ii,hh = self.cover[a]
                valid = active[a][ii] & active[a+1][hh]
                gap = S[a][ii]*up[a+1][hh]-up[a][ii]*S[a+1][hh]
                bad = np.flatnonzero(valid & (gap<0))
                record["cover trials"] += int(valid.sum())
                record["cover violations"] += len(bad)
                if len(bad):
                    t = int(bad[np.argmin(gap[bad])])
                    f,h = int(ii[t]),int(hh[t])
                    wit = (E.bit_count(),E,a,j,self.sp[a][f],self.sp[a+1][h],desc,
                           int(S[a][f]),int(up[a][f]),int(S[a+1][h]),int(up[a+1][h]))
                    if "cover witness" not in record or wit < record["cover witness"]:
                        record["cover witness"] = wit
        g1 = sum(B[i]-A for i in range(1,r-1))
        D = g1**2-4*A*g2
        record["matroids"] += 1
        record["aggregate violations"] += sum(v<0 for v in pairs.values())
        record["negative D"] += int(D<0)
        for (i,j),v in pairs.items():
            score = (Fraction(v,B[i]*B[j]),E,i,j,desc,(A,g1,g2),D)
            if "closest pair" not in record or score < record["closest pair"]:
                record["closest pair"] = score
        if D<0:
            print("DISCRIMINANT CANDIDATE",r,E,desc,A,g1,g2,D,flush=True)

def coord_reps(d):
    N = 1<<d
    masks = sorted((x for x in range(N) if x.bit_count()>=2),key=lambda x:(x.bit_count(),x))
    seed = 1 | sum(1<<(1<<i) for i in range(d))
    perms = [[sum(1<<p[i] for i in bits(x)) for x in range(N)] for p in permutations(range(d))]
    seen = set()
    def gen(at,m):
        if at==len(masks):
            if m not in seen:
                for p in perms:
                    seen.add(sum(1<<p[x] for x in bits(m)))
                yield m
            return
        x = masks[at]
        yield from gen(at+1,m)
        if all(m>>(x^(1<<i))&1 for i in bits(x)):
            yield from gen(at+1,m|1<<x)
    yield from gen(0,seed)

rng = random.Random(730103)
for r in (5,6):
    G = Geometry(r)
    N = 1<<(r-1)
    whole = (1<<(2*N-1))-1
    for series in ("affine-coordinate","unequal-fibers","general-binary"):
        rec = Counter()
        seen = set()
        if series=="affine-coordinate":
            it = (((whole ^ ((1<<(N-1))-1)) | (m>>1),"coordinate") for m in coord_reps(r-1))
        else:
            def generate():
                for rep in range(800):
                    if series=="general-binary":
                        pts = rng.sample(range(1,2*N),rng.randrange(r+1,2*N))
                    else:
                        # Fiber over y consists of y and N+y. A full subspace
                        # of doubled fibers, with extremely uneven coverage outside,
                        # stresses monotonicity under contraction of the point N.
                        k = rng.randrange(1,r-1)
                        p = rng.randrange(1,10)
                        t = rng.randrange(0,10)
                        pts = [N]
                        for y in range(1,N):
                            if y < 1<<k or rng.randrange(10)<p:
                                pts.append(y if rng.randrange(2) else y+N)
                                if y < 1<<k or rng.randrange(10)<t:
                                    pts.append((pts[-1]^N))
                    yield sum(1<<(x-1) for x in pts),series
            it = generate()
        for E,desc in it:
            if E not in seen:
                G.test(E,desc,rec)
                seen.add(E)
        print("rank",r,series,dict(rec),flush=True)
```
