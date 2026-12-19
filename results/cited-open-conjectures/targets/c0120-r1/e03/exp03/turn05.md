```python
from itertools import permutations, islice
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
E = tuple(256**i for i in range(8))
bias = 128*sum(E)
def pack(a):
    return sum(x*e for x,e in zip(a,E))
def unpack(t):
    return tuple(((t+bias)>>(8*i)&255)-128 for i in range(8))

edges = [(i,j) for i in (0,2,4,6) for j in (i-1,i+1) if 0<=j<8]
F = []
for lo,hi in [(1,5),(1,7),(3,7),(3,8)]:
    I = set(range(lo-1,hi))
    b = [-int(i in I) for i in range(8)]
    for i,j in edges:
        b[i] += j in I
    f = []
    for s in range(256):
        J = {i for i in range(8) if s>>i&1}
        if not J<=I or any(i in J and j in I-J for i,j in edges):
            continue
        a = b.copy()
        for i,j in edges:
            a[i] -= j in J
            a[j] += i in J
        f.append((s,pack(a)))
    F.append(f)

# Let p be the nine prefix sums of Bw, modulo a common constant.
# A connected run of additions/removals on [i,j) costs +/-(p[j]-p[i]).
# Every difference from a feasible subset splits into independently feasible runs.
# Thus every unique-minimum vertex is seen in some strict ordering of p.
mats = [np.array([[(s>>i)&1 for i in range(8)] for s,_ in f],dtype=np.int16).T for f in F]
codes = set()
it = permutations(range(9))
while block := list(islice(it,4096)):
    p = np.array(block,dtype=np.int16)
    c = p[:,1:]-p[:,:-1]
    code = np.zeros(len(block),dtype=np.int32)
    for mat in mats:
        scores = c @ mat
        idx = scores.argmin(axis=1)
        assert np.all((scores==scores.min(axis=1)[:,None]).sum(axis=1)==1)
        code = code*64+idx
    codes.update(np.unique(code).tolist())
print("strict orders 9!; distinct minimizing tuples:",len(codes),flush=True)

ALL = 511
def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def cone(code):
    ix = []
    for _ in F:
        ix.append(code%64)
        code //= 64
    ix.reverse()
    v = sum(f[t][1] for f,t in zip(F,ix))
    adj = [0]*9
    for f,t in zip(F,ix):
        s = f[t][0]
        legal = {u for u,_ in f}
        for u,_ in f:
            k = 0
            while k<8:
                if not ((s^u)>>k&1):
                    k += 1
                    continue
                i = k
                sign = u>>i&1
                while k<8 and ((s^u)>>k&1) and (u>>k&1)==sign:
                    k += 1
                assert s ^ (((1<<(k-i))-1)<<i) in legal
                a,b = (i,k) if sign else (k,i)
                adj[a] |= 1<<b
    tc = adj.copy()
    for k in range(9):
        for i in range(9):
            if tc[i]>>k&1:
                tc[i] |= tc[k]
    assert all(not (x>>i&1) for i,x in enumerate(tc))
    pred = [sum(1<<i for i in range(9) if tc[i]>>j&1) for j in range(9)]
    cover = [sum(1<<j for j in indices(tc[i]) if not tc[i]&pred[j]) for i in range(9)]
    return ix,v,cover

def minimal_potentials(out):
    es = [(a,b) for a in range(9) for b in indices(out[a])]
    inc = [[] for _ in range(9)]
    for a,b in es:
        inc[a].append((b,1))
        inc[b].append((a,-1))
    p = [None]*9
    p[0] = 0
    stack = [0]
    ranked = True
    while stack:
        a = stack.pop()
        for b,t in inc[a]:
            if p[b] is None:
                p[b] = p[a]+t
                stack.append(b)
            elif p[b]!=p[a]+t:
                ranked = False
    assert None not in p
    if ranked:
        return True,[tuple(x-min(p) for x in p)]

    # A strict integer potential is minimal in its cover gaps iff the DAG,
    # augmented by reverse arcs of all unit gaps, is strongly connected.
    # Otherwise subtract 1 on a sink component of the augmented DAG of SCCs.
    # Minimal potentials have contiguous levels (span <=8), with a tight edge
    # across each adjacent-level cut. Enumerate just such ordered layerings.
    pred = [sum(1<<a for a in range(9) if out[a]>>b&1) for b in range(9)]
    mins = [sum(1<<a for a in indices(rem) if not pred[a]&rem) for rem in range(512)]
    outs = [0]*512
    for m in range(1,512):
        bit = m & -m
        outs[m] = outs[m^bit] | out[bit.bit_length()-1]
    result = []
    def visit(rem,prev,h):
        if not rem:
            tc = out.copy()
            for a,b in es:
                if p[b]==p[a]+1:
                    tc[b] |= 1<<a
            for k in range(9):
                for i in range(9):
                    if tc[i]>>k&1:
                        tc[i] |= tc[k]
            if all(x==ALL for x in tc):
                result.append(tuple(p))
            return
        avail = part = mins[rem]
        while part:
            if not prev or outs[prev]&part:
                for a in indices(part):
                    p[a] = h
                visit(rem^part,part,h+1)
            part = (part-1)&avail
    visit(ALL,0,0)
    assert result
    return False,result

jobs = []
ranked_count = 0
vertices = set()
hist = Counter()
for code in sorted(codes):
    ix,v,cover = cone(code)
    assert v not in vertices
    vertices.add(v)
    ranked,ps = minimal_potentials(cover)
    ranked_count += int(ranked)
    hist[len(ps)] += 1
    jobs.extend((ix,v,p) for p in ps)
print("all vertices / ranked / minimal height windows:",len(vertices),ranked_count,len(jobs),
      "; windows per vertex histogram:",dict(hist),flush=True)

def unit():
    return [{0:1},{},{},{},{},{}]
def conv(a,b):
    c = [{} for _ in range(6)]
    for h,A in enumerate(a):
        if A:
            for g in range(6-h):
                B = b[g]
                if B:
                    C = c[h+g]
                    for u,x in A.items():
                        for v,y in B.items():
                            t = u+v
                            C[t] = C.get(t,0)+x*y
    return c

rows,deg,live,values,ids = [],[],[],[],{}
binoms = [tuple(comb(m,k) for k in range(6)) for m in range(11)]
def intern(a):
    a = tuple(a)
    r = ids.get(a)
    if r is None:
        r = ids[a] = len(rows)
        rows.append(a)
        nz = [k for k,x in enumerate(a) if x]
        deg.append(max(nz,default=-1))
        live.append((62 & (-1<<min(nz))) if nz else 0)
        values.append(tuple(sum(x*y for x,y in zip(a,b)) for b in binoms))
    return r
zero = intern((0,)*6)
def ev(r,m):
    return sum(x*comb(m,k) for k,x in enumerate(rows[r]))
def table(ix,p):
    c = [b-a for a,b in zip(p,p[1:])]
    w = [0]*8
    for i in (0,2,4,6):
        w[i+1] = c[i]-(w[i-1] if i else 0)
    for i in (7,5,3,1):
        w[i-1] = -c[i]-(w[i+1] if i<7 else 0)
    score = [0]*256
    for s in range(1,256):
        bit = s&-s
        score[s] = score[s^bit]+c[bit.bit_length()-1]
    P = unit()
    for f,t in zip(F,ix):
        s0,k0 = f[t]
        A = [{} for _ in range(6)]
        for s,k in f:
            h = score[s]-score[s0]
            assert h>=0 and (h==0)==(s==s0)
            if h<=5:
                A[h][k-k0] = 1
        P = conv(P,A)
    assert P[0]=={0:1}
    P[0] = {}
    power = unit()
    tab = {}
    for k in range(6):
        for layer in power:
            for u,x in layer.items():
                if u not in tab:
                    tab[u] = [0]*6
                tab[u][k] = x
        if k<5:
            power = conv(power,P)
    return tuple(w),{u:intern(a) for u,a in tab.items()}

@lru_cache(None)
def cert(l,c,r):
    row = [y*y-x*z for x,y,z in zip(values[l],values[c],values[r])]
    dif = []
    while row:
        dif.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    lead = next((x for x in reversed(dif) if x),0)
    if lead<0:
        m = 1
        while ev(c,m)**2 >= ev(l,m)*ev(r,m):
            m *= 2
        return -1,-1,m,0,0
    s = 0
    while min(dif)<0:
        if dif[0]<0:
            return int(lead>0),-1,s,0,0
        dif = [x+y for x,y in zip(dif,dif[1:]+[0])]
        s += 1
    a,b,d = deg[l],deg[c],deg[r]
    if b>=0 and 2*b==a+d:
        return int(lead>0),s,None,rows[c][b]**2*factorial(a)*factorial(d),rows[l][a]*rows[r][d]*factorial(b)**2
    return int(lead>0),s,None,0,0

def run():
    tested,offsets,lines = 0,0,0
    vs = set()
    cmpdeg,signs,shifts = Counter(),Counter(),Counter()
    bestn,bestd,example = 0,0,None
    for ix,v,p in jobs:
        if tested and monotonic()-start>235:
            break
        w,T = table(ix,p)
        for j,e in enumerate(E):
            starts = {}
            for u,l in T.items():
                # Onset in m is the first nonzero binomial coefficient index.
                # All supports stabilize inside this window at m=5.
                st = live[l] & ~live[T.get(u-e,zero)]
                if st:
                    q = (((u+bias)>>(8*j))&255)-128
                    base = u-q*e
                    seen = starts.get(base,0)
                    if seen&st:
                        mask = seen&st
                        m = (mask&-mask).bit_length()-1
                        qs = [t for t in range(-64,65) if live[T.get(base+t*e,zero)]>>m&1]
                        a,b = next((a,b) for a,b in zip(qs,qs[1:]) if b>a+1)
                        exact = []
                        for t in (a,a+1,b):
                            delta = unpack(base+t*e)
                            alpha = tuple(m*x+y for x,y in zip(unpack(v),delta))
                            exact.append((alpha,ev(T.get(base+t*e,zero),m)))
                        print("UNIMODALITY WITNESS w,v,j,m,exponents and coefficients",
                              w,unpack(v),j+1,m,exact,flush=True)
                        return
                    starts[base] = seen|st
                r = T.get(u+2*e)
                if r is None:
                    continue
                c = T.get(u+e,zero)
                n = 2*deg[c]-deg[l]-deg[r]
                cmpdeg[(n>0)-(n<0)] += 1
                lead,s,m,num,den = cert(min(l,r),c,max(l,r))
                signs[lead] += 1
                shifts[s] += 1
                if m is not None:
                    delta = unpack(u+e)
                    alpha = tuple(m*x+y for x,y in zip(unpack(v),delta))
                    abc = tuple(ev(t,m) for t in (l,c,r))
                    print("LC WITNESS w,v,delta,j,m,alpha,coeffs,D",w,unpack(v),delta,j+1,m,
                          alpha,abc,abc[1]**2-abc[0]*abc[2],flush=True)
                    return
                if den and (not bestd or num*bestd<bestn*den):
                    bestn,bestd = num,den
                    example = (w,unpack(v),unpack(u+e),j+1,tuple(rows[t] for t in (l,c,r)))
            lines += len(starts)
        tested += 1
        vs.add(v)
        offsets += len(T)
    print("complete:",tested==len(jobs),"; windows, vertices, offsets, nonempty eventual window slices, triples:",
          tested,len(vs),offsets,lines,sum(signs.values()))
    print("degree comparisons, actual leading signs, all-integer certificate shifts:",
          dict(cmpdeg),dict(signs),dict(shifts))
    print("no window support gaps for any m; distinct polynomial triples up to reversal:",cert.cache_info().currsize)
    if bestd:
        print("minimum finite limiting ratio, example w,v,delta,j,rows:",Fraction(bestn,bestd),example)
    print("seconds:",round(monotonic()-start,2),flush=True)
run()
```
