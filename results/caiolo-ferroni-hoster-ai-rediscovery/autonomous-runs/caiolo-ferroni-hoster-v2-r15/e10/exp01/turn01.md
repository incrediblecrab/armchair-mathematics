```python
import time, math, random, itertools
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

start = time.monotonic()
rng = random.Random(730341)

# Coordinates 0..6 are K, 7..10 are the four directions; q uses bits 0..2.
# D = K + <e1>. A section X is classified by the dimensions and q-images
# of X intersect K, X intersect D, X, and by the surviving marked columns.
root = (11, 7, 8, 255, 255, 255, 1, 3)

def hyperplanes(state):
    d,k,a,I,J,L,e,m = state
    reps = {0:0}
    tables = []
    left = 0
    active = 0
    for right,image in ((k,I),(a,J),(d,L)):
        pos = left
        for z in range(1,8):
            if image >> z & 1 and z not in reps:
                reps.update({y^z:w^(1<<pos) for y,w in reps.items()})
                active |= 1<<pos
                pos += 1
        assert pos <= right and sum(1<<y for y in reps) == image
        if len(tables)==1 and e:
            assert pos < right
        if len(tables)==2:
            assert pos+m <= right
        tables.append([image if not h or h & ~active else
                       sum(1<<y for y,w in reps.items() if (h&w).bit_count()%2==0)
                       for h in range(1<<right)])
        left = right
    out = Counter()
    for h in range(1,1<<d):
        hk,ha = h% (1<<k),h% (1<<a)
        out[(d-1,k-bool(hk),a-bool(ha),tables[0][hk],tables[1][ha],
             tables[2][h],int(bool(e) and not (h>>(a-1)&1)),
             m-(h>>(d-m)).bit_count())] += 1
    return out

states, covers = {11:[root]}, {}
for d in range(11,0,-1):
    rows = [hyperplanes(s) for s in states[d]]
    states[d-1] = sorted(set().union(*(row.keys() for row in rows)))
    idx = {s:i for i,s in enumerate(states[d-1])}
    ii,jj,vv = [],[],[]
    for i,row in enumerate(rows):
        for s,v in row.items():
            ii.append(i); jj.append(idx[s]); vv.append(v)
    covers[d] = csr_matrix((np.array(vv,dtype=np.int64),(ii,jj)),
                           shape=(len(rows),len(idx)))
assert len(states[0])==1
print("section types by dimension:", [len(states[d]) for d in range(12)], flush=True)

btab,ctab = {},{}
for d,ss in states.items():
    bt,ct = [],[]
    for n,k,a,I,J,L,e,m in ss:
        def fibers(dim,img):
            return [(1<<dim)//img.bit_count()*((img&mask).bit_count())
                    for mask in range(256)]
        u,v,w = fibers(k,I),fibers(a,J),fibers(d,L)
        bt.append([v[z]-u[z]+e*(not z&1) for z in range(256)])
        ct.append([w[z]-v[z]+u[z]-(z&1)+m*(not z&1) for z in range(256)])
    btab[d],ctab[d] = np.array(bt,dtype=np.int16).T.copy(),np.array(ct,dtype=np.int16).T.copy()

def gammas(flags):
    h = flags.astype(object)
    for j in range(8):
        v = h.reshape(len(h),-1,2,1<<j)
        v[:,:,1,:] -= v[:,:,0,:]
    return [tuple(sum(row[255^s] for s in range(128)
                      if not (s&(s<<1)) and s.bit_count()==i) for i in range(5))
            for row in h]

divisor = {d:np.array([(1<<(d-s.bit_length()))-1 for s in range(1<<min(8,d-1))],
                       dtype=np.int64) for d in range(1,12)}

def compute(B,C):
    size = {d:btab[d][B]+ctab[d][C] for d in range(12)}
    flat = {d:size[d]>np.maximum.reduceat(size[d-1][covers[d].indices],
                                          covers[d].indptr[:-1]) for d in range(1,12)}
    if not flat[11][0]:
        return
    f = np.ones((1,1),dtype=np.int64)
    for d in range(1,12):
        # For a chain with largest rank j, exactly 2^(d-j)-1 ambient
        # hyperplanes contain it, whether or not those hyperplanes are flats.
        # Even the undivided sum is < 2^(11+10+...+3) = 2^63.
        f = (covers[d] @ f)//divisor[d]
        if d<=8:
            f = np.concatenate((f,f*flat[d][:,None]),axis=1)
        if d==9:
            df = np.zeros_like(f)
            df[:,128:] = (f[:,:128]-f[:,128:])*flat[d][:,None]
            delta = gammas(df)
    return gammas(f)[0],delta

ix9 = {s:i for i,s in enumerate(states[9])}
ambient9 = (covers[11] @ covers[10]).toarray()[0]
assert np.all(ambient9%3==0)
ambient9 //= 3
assert sum(ambient9)==2047*1023//3

def restriction(h,g):
    vals = []
    for n in (7,8,11):
        u,v = h% (1<<n),g% (1<<n)
        row = {0,u,v,u^v}
        eq = [w for w in row if w<8]
        vals.append((n-(len(row).bit_length()-1),
                     sum(1<<q for q in range(8) if all((q&w).bit_count()%2==0 for w in eq))))
    (k,I),(a,J),(d,L) = vals
    return ix9[(d,k,a,I,J,L,int(not ((h|g)&128)),3-(((h|g)>>8).bit_count()))]

lines = []
for u in range(1,1024):
    v = ((u&0x2aa)>>1)^((u&0x155)<<1)^(u&0x2aa)
    if u==min(u,v,u^v):
        lines.append((u,v))
assert len(lines)==341

orient = []
for seed in range(33):
    span = [0]
    rr = random.Random(seed)
    for i in range(10):
        w = 1<<i
        if seed:
            while (w:=rr.randrange(1,2048)) in span:
                pass
        span += [s^w for s in span]
    orient.append(Counter(restriction(span[u],span[v]) for u,v in lines))
assert all(sum(c.values())==341 for c in orient)

def value(g,t):
    if t is None: return g[4]
    p,q = t.numerator,t.denominator
    return sum(a*p**i*q**(4-i) for i,a in enumerate(g))

def cuts(g):
    roots = np.roots([float(v)/g[4] for v in reversed(g)])
    if any(abs(z.imag)>1e-8 or z.real>=0 for z in roots):
        return None
    r = sorted(float(z.real) for z in roots)
    return [[None]] + [list(dict.fromkeys(Fraction(float(-math.exp(
        (1-w)*math.log(-x)+w*math.log(-y)))).limit_denominator(512)
        for w in (.5,.35,.65,.2,.8))) for x,y in zip(r,r[1:])] + [[Fraction(0)]]

def group(delta,mults):
    c = Counter()
    for j,m in mults:
        if m and any(delta[j]): c[delta[j]] += int(m)
    return c

def certificate(g,gr,ts):
    result = []
    for j,options in enumerate(ts):
        sign = (-1)**j
        for t in options:
            margin = sign*value(g,t)
            # Every spread uses at most 341 lines. With actual orientation
            # multiplicities this minimum is attained by a switch subset.
            bad = sorted((v,n) for dg,n in gr.items() if (v:=sign*value(dg,t))<0)
            left = 341
            for v,n in bad:
                take = min(n,left)
                margin += v*take
                left -= take
                if not left: break
            if margin>0:
                result.append((str(t),margin))
                break
        else: return None
    return result

def lagsearch(g,gr):
    # At rational t try integer switch counts cancelling G'(t), and the
    # extremes of G(t) and G''(t); evaluate every candidate exactly.
    dirs = list(gr)
    ns = [gr[d] for d in dirs]
    for t in map(Fraction,("-3","-1","-1/2","-1/4","-13/128","-1/16","-1/32")):
        p,q = t.numerator,t.denominator
        def jet(v):
            return tuple(sum(math.prod(range(i-j+1,i+1))*v[i]*p**(i-j)*q**(4-i)
                             for i in range(j,5)) for j in range(3))
        b = jet(g); D = list(map(jet,dirs))
        for index,sg in itertools.product(range(3),(-1,1)):
            k = [n if sg*d[index]>0 else 0 for n,d in zip(ns,D)]
            for step in range(2):
                v = [b[i]+sum(a*d[i] for a,d in zip(k,D)) for i in range(3)]
                lag = v[1]**2-v[0]*v[2]
                if lag<0:
                    return str(t),lag,[(i,a) for i,a in enumerate(k) if a],dirs
                if not step:
                    for i,d in enumerate(D):
                        if d[1]:
                            a = min(ns[i],max(0,k[i]+round(Fraction(-v[1],d[1]))))
                            v[1] += (a-k[i])*d[1]; k[i]=a

maps = []
for a,b,c in itertools.permutations(range(1,8),3):
    if a^b==c: continue
    f = [0,a,b,a^b,c,a^c,b^c,a^b^c]
    maps.append([sum(1<<f[i] for i in range(8) if z>>i&1) for z in range(256)])
seen = set()
reps = []
for B in range(256):
    for C in range(256):
        if (B,C) not in seen:
            orbit = {(f[B],f[C]) for f in maps}
            seen.update(orbit); reps.append((B,C,len(orbit)))
assert len(reps)==1056
rng.shuffle(reps)
special = [(22,14),(255,0),(1,255),(255,255),(0,22),(22,0)]
todo = [(B,C,0) for B,C in special]+reps
stats = Counter()
badboxes = []
example = None
for it,(B,C,weight) in enumerate(todo):
    if time.monotonic()-start>232: break
    ans = compute(B,C)
    if weight: stats["orbits visited"]+=1
    if ans is None: continue
    g,delta = ans
    ts = cuts(g)
    if ts is None:
        print("BASE REQUIRES STURM",B,C,g,flush=True); break
    universal = group(delta,enumerate(ambient9))
    uc = certificate(g,universal,ts)
    if weight:
        stats["full rank orbits"]+=1
        stats["full rank mask pairs"]+=weight
        if uc:
            stats["arbitrary orientation orbits"]+=1
            stats["arbitrary orientation mask pairs"]+=weight
    if it < len(special) or not uc:
        ok = 0
        for seed,counts in enumerate(orient):
            gr = group(delta,counts.items())
            cert = certificate(g,gr,ts)
            if cert: ok+=1
            if not cert or (it==0 and seed==0):
                hit = lagsearch(g,gr)
                if hit:
                    print("NEGATIVE LAGUERRE",B,C,seed,g,hit,flush=True)
                    raise SystemExit
            if it==0 and seed==0:
                allg = tuple(v+sum(n*d[i] for d,n in gr.items()) for i,v in enumerate(g))
                T = sp.symbols("t")
                polynomial = sp.Poly.from_list(list(reversed(allg)),gens=T)
                sq = polynomial.sqf_part()
                example = (B,C,seed,len(gr),sum(gr.values()),g,allg,cert,
                           (sq.degree(),sq.count_roots(-sp.oo,0),sq.count_roots(0,sp.oo)))
        if it<len(special):
            print("seed masks",B,C,"all orientations bound",bool(uc),"boxes",ok,
                  "of",len(orient),flush=True)
        if weight and not uc:
            stats["individual orientation boxes certified"]+=ok
            stats["individual orientation boxes unresolved"]+=len(orient)-ok
            if ok<len(orient) and len(badboxes)<8: badboxes.append((B,C,ok))
    if it==0: print("example",example,flush=True)
print("totals",dict(stats),"unresolved examples",badboxes,"seconds",round(time.monotonic()-start,2))
```
