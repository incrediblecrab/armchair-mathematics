```python
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
N, M, target = 256, 16, 161

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m

def rot(m,x,n):
    return (m >> x) | ((m & ((1 << x)-1)) << (n-x))

def scale(m,u,n):
    return mask((u*x)%n for x in bits(m))

def free(m,n):
    for x in bits(m):
        b = m & rot(m,x,n)
        if any(b & rot(b,y,n) for y in bits(b)):
            return False
    return True

def schur(m,n):
    return sum((m & rot(m,x,n)) << (x*n) for x in bits(m))

def rect(m,n):
    full = (1 << n)-1
    sig = 0
    for x in range(n):
        b = m & rot(m,x,n)
        if 2*b.bit_count()>n:
            row = full
        else:
            row = 0
            for y in bits(b):
                row |= rot(b,y,n)
                if row==full:
                    break
        sig |= row << (x*n)
    return sig

tab = set()
for Q in (1,2,4,8,16):
    H = M//Q
    for a in range(1,M,2):
        for b in range(1,max(2,H),2):
            for t in range(M):
                coords = [(i,j,(t+a*i+Q*b*j)%M) for i in range(Q) for j in range(H)]
                assert len({v for _,_,v in coords})==M
                for L in range(Q+1):
                    for K in range(H+1):
                        keep = mask(v for i,j,v in coords if i>=L or (i<L and j>=K))
                        assert keep.bit_count()==M-L*K
                        tab.add(keep)
lift = {p:mask(2*i for i in bits(p)) for p in tab}
# D,F,J are the parts divisible by 4,8,16, divided by those factors.
# The odd-generator (x,x,x) bound |S| <= n/2 + |S intersect 4Z_n|
# and Prop. 2 give |D|>=33, |F|>=12, |J|>=1.
fseen, fs = set(), []
for j in tab:
    if not j or not free(j,M):
        continue
    for h in tab:
        if j.bit_count()+h.bit_count()<12:
            continue
        f = lift[j] | (lift[h]<<1)
        if f in fseen or not free(f,32):
            continue
        orb = {scale(f,u,32) for u in range(1,32,2)}
        fseen.update(orb)
        fs.append((f,len(orb)))
print("N, deleted-box masks per lane, qualifying F, F unit orbits:",
      N,len(tab),len(fseen),len(fs), flush=True)

# The other seven lanes modulo 8 each consist of two deleted boxes.
# A Schur pair (x,y) in F forbids every translate of {0,x,y,x+y}
# in each of these lanes. Compute the exact single-lane capacity when
# large enough to matter, normalizing the larger half by translation.
mincap = (target-max(f.bit_count() for f,w in fs)+6)//7
reps = {min(rot(p,i,M) for i in range(M)) for p in tab}
by_sig = {}
for p in reps:
    for h in tab:
        s = p.bit_count()+h.bit_count()
        if s<mincap or h.bit_count()>p.bit_count():
            continue
        sig = rect(lift[p] | (lift[h]<<1),32)
        by_sig[sig] = max(s,by_sig.get(sig,0))
rows = sorted(((s,sig) for sig,s in by_sig.items()),reverse=True)
surv = []
for f,w in fs:
    k = f.bit_count()
    sf = schur(f,32)
    for cap,sig in rows:
        if k+7*cap<target:
            break
        if not sf & sig:
            surv.append((f,w,cap))
            break
print("minimum capacity tabulated, distinct signatures:",mincap,len(rows))
print("F after capacity screen: (size,cap) -> unit orbits:",
      sorted(Counter((f.bit_count(),c) for f,w,c in surv).items()),flush=True)

# Complete mixed-cube clauses for D=2F union (2G+1) in Z64.
mixed = defaultdict(set)
for x,y,z in combinations_with_replacement(range(64),3):
    if (x|y|z)&1:
        ss = (x,y,z,(x+y)%64,(x+z)%64,(y+z)%64,(x+y+z)%64)
        mixed[mask(v//2 for v in ss if not v%2)].add(mask(v//2 for v in ss if v%2))
vs = list(range(1,33))
cards = {k:CardEnc.atleast(vs,bound=k,top_id=32,encoding=EncType.seqcounter).clauses
         for k in {max(33-f.bit_count(),target-f.bit_count()-6*c) for f,w,c in surv}}
def block(m,vs):
    return [-v if m>>i&1 else v for i,v in enumerate(vs)]

dcnt, remaining, stop = Counter(), set(), False
done = 0
for f,w,cap in sorted(surv):
    if monotonic()-start>235:
        stop=True
        break
    gmin = max(33-f.bit_count(),target-f.bit_count()-6*cap)
    bad = set()
    for b,os in mixed.items():
        if not b & ~f:
            bad.update(os)
    cs = [[-i-1 for i in bits(o)] for o in bad] + cards[gmin]
    with Solver(name='cadical195',bootstrap_with=cs) as sol:
        while sol.solve():
            if monotonic()-start>240:
                stop=True
                break
            g = mask(l-1 for l in sol.get_model() if 1<=l<=32)
            okay = True
            for parity in (0,1):
                h = mask(i for i in range(M) if g>>(2*i+parity)&1)
                if h not in tab:
                    sol.add_clause(block(h,vs[parity::2]))
                    okay = False
            if not okay:
                continue
            d = mask(2*i for i in bits(f)) | mask(2*i+1 for i in bits(g))
            assert free(d,64)
            dcnt[d.bit_count()] += w
            # One of the three other cosets modulo 4 must reach 'need':
            # the even-layer condition also applies to the 2 mod 4 coset.
            need = max((target-d.bit_count()+2)//3,76-d.bit_count())
            bound = 64
            for x in bits(d):
                if d>>((2*x)%64)&1:
                    period = 64//(x&-x)
                    bound = min(bound,(64//period)*(2*period//3))
            if bound>=need:
                remaining.add(min(scale(d,u,64) for u in range(1,64,2)))
            sol.add_clause(block(g,vs))
    if stop:
        break
    done += 1
print("F orbits fully processed / total, time guard:",done,len(surv),stop)
print("D enumerated by size, weighted:",sorted(dcnt.items()))
print("D unit representatives after cyclic three-term bound:",len(remaining))
if len(remaining)<=100:
    print("D masks:",sorted(remaining))
print("seconds:",round(monotonic()-start,2),flush=True)
```
