```python
from math import comb, floor
from functools import cache
from fractions import Fraction
import numpy as np
import sympy as sp

def addto(out, p, m):
    for i, v in enumerate(p):
        out[i] += m*v

@cache
def times_ones(p, j):
    out = [0]*(len(p)+j)
    for h in range(j+1):
        for i, v in enumerate(p):
            out[h+i] += v
    return tuple(out)

# C_j=(-1)^j(1+...+x^j). aug is the bottom row of C^{-1}.
@cache
def boolean_aug(k):
    if k == 0:
        return (1,)
    out = [0]*(k+1)
    for i in range(k):
        j = k-i
        addto(out, times_ones(boolean_aug(i), j), (-1)**(j+1)*comb(k,i))
    return tuple(out)

@cache
def full_aug(a, s, h):
    # Lower interval of a flat containing the whole block and h outside points.
    k = a+h
    out = [0]*(k+1)
    for i in range(a):
        for l in range(h+1):
            j = k-i-l
            addto(out, times_ones(boolean_aug(i+l), j),
                  (-1)**(j+1)*comb(s,i)*comb(h,l))
    for l in range(h):
        j = h-l
        addto(out, times_ones(full_aug(a,s,l), j), (-1)**(j+1)*comb(h,l))
    return tuple(out)

@cache
def term(r, aug):
    # Eliminate the top entry of C^{-1} in H*=C^{-1} Z(-x).
    j = r-(len(aug)-1)
    return tuple((-1)**(j+1)*v for v in times_ones(aug, j-1))

def to_Q(H):
    D = len(H)-1
    assert H == H[::-1]
    g = []
    for i in range(D//2+1):
        g.append(H[i]-sum(v*comb(D-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)  # descending coefficients of Q

@cache
def uniform(r, n):
    H = [0]*r
    for k in range(r):
        addto(H, term(r,boolean_aug(k)), comb(n,k))
    return to_Q(H)

@cache
def delta(r,n,a,s):
    # Replace the uniform proper flats having >=a block elements by the
    # whole-block proper flats. All other lower intervals are unchanged.
    H = [0]*r
    for h in range(r-a):
        m = comb(n-s,h)
        addto(H, term(r,full_aug(a,s,h)), m)
        for i in range(a,min(s,r-1-h)+1):
            addto(H,term(r,boolean_aug(i+h)),-m*comb(s,i))
    return to_Q(H)

def plus(*ps):
    return tuple(map(sum,zip(*ps)))

assert uniform(3,4) == (3,5)  # 3(1+x)^2+5x

def placements(n, key):
    a,s,b,t = key
    return ((a,(1<<s)-1), (b,((1<<t)-1)<<(n-t)))

def blocks_text(blocks):
    return [(a,[i+1 for i in range(B.bit_length()) if B>>i & 1]) for a,B in blocks]

def root_guides(qs):
    A = np.asarray(qs,dtype=float)
    d = A.shape[1]-1
    C = np.zeros((len(qs),d,d))
    C[:,0,:] = -A[:,1:]/A[:,:1]
    C[:,1:,:-1] = np.eye(d-1)
    z = np.linalg.eigvals(C)
    R = np.sort(z.real,axis=1)
    gap = np.min(R[:,:-1]/R[:,1:],axis=1)
    return R, gap

def dyadic(l,h):
    if not l < h:
        return None
    for k in range(49):
        den = 1<<k
        p = floor(0.5*(l+h)*den+0.5)
        if l < p/den < h:
            return Fraction(p,den)
    return None

def common_cuts(lo,hi):
    return tuple(dyadic(float(l),float(h)) for l,h in zip(hi[:-1],lo[1:]))

def signed_values(q,cuts):
    d = len(q)-1
    out = [q[0]]
    for i,c in enumerate(cuts):
        a,b = c.numerator,c.denominator
        v, power = q[0],1
        for coef in q[1:]:
            power *= b
            v = a*v + power*coef
        out.append((-1)**(d-1-i)*v)
    out.append(q[-1])
    return out

y = sp.Symbol("y")
def sturm(q):
    f = sp.Poly.from_list(q,gens=y,domain=sp.QQ)
    sf = f.sqf_part()
    chain = sf.sturm()
    def variations(seq):
        seq = [int(sp.sign(v)) for v in seq if v]
        return sum(a!=b for a,b in zip(seq,seq[1:]))
    vminus = variations([p.LC()*(-1)**p.degree() for p in chain])
    vzero = variations([p.eval(0) for p in chain])
    vplus = variations([p.LC() for p in chain])
    return sf.degree(), (vminus,vzero,vplus)

def first_extension_possible(r,n,key):
    a,s,b,t = key
    k = max(0,s+t-n)
    for c in range(1,r):
        if c in (a,b) or min(a,b)+c < r:
            continue
        u,v = a+c-r,b+c-r
        L,R = min(s-k,u),min(t-k,v)
        maxsize = n-s-t+k+L+R+min(k,u-L,v-R)
        if maxsize >= c+1:
            return True
    return False

def extensions(r,n,blocks):
    bits = [1<<i for i in range(n)]
    bits.sort(key=lambda e:sum(bool(e&B) for a,B in blocks))
    used = {a for a,B in blocks}
    for c in range(1,r):
        if c in used or any(a+c<r for a,B in blocks):
            continue
        T = 0
        for e in bits:
            U = T|e
            if any((B&U).bit_count()>a+c-r for a,B in blocks):
                continue
            T = U
            s = T.bit_count()
            if s > c:
                yield c,T
            if s == n-r+c-1:
                break

def direct(r,n,blocks):
    # Independent rank computation by maximizing independent-subset size.
    N = 1<<n
    rk = [0]*N
    for F in range(1,N):
        k = F.bit_count()
        if k<=r and all((F&B).bit_count()<=a for a,B in blocks):
            rk[F] = k
        else:
            t = F
            while t:
                e = t&-t
                rk[F] = max(rk[F],rk[F^e])
                t ^= e
    assert rk[-1] == r
    rows = {0:(1,)}
    for F in range(1,N-1):
        if any(rk[F | (1<<i)] == rk[F] for i in range(n) if not F>>i & 1):
            continue
        v = [0]*(rk[F]+1)
        L = (F-1)&F
        while True:
            if L in rows:
                j = rk[F]-rk[L]
                addto(v,times_ones(rows[L],j),(-1)**(j+1))
            if not L:
                break
            L = (L-1)&F
        rows[F] = tuple(v)
    H = [0]*r
    for v in rows.values():
        addto(H,term(r,v),1)
    return len(rows)+1,tuple(H),to_Q(H)

for r in (7,9,11):
    d = (r-1)//2
    low, high = np.full(d,np.inf), np.full(d,-np.inf)
    batches = []
    best = [None,None]
    counts = [0,0]
    max_blocks = 0
    nonextendible_minima = 0

    def assess(n,qs,labels,kind):
        nonlocal_dummy = None
        R,gaps = root_guides(qs)
        lo,hi = R.min(axis=0),R.max(axis=0)
        np.minimum(low,lo,out=low)
        np.maximum(high,hi,out=high)
        cuts = common_cuts(lo,hi)
        for i,q in enumerate(qs):
            cs = cuts if None not in cuts else common_cuts(R[i],R[i])
            if None in cs or min(signed_values(q,cs)) <= 0:
                deg,V = sturm(q)
                if deg != d or V != (d,0,0):
                    B = placements(n,labels[i]) if kind==0 else labels[i]
                    print("STURM EXCEPTION",r,n,blocks_text(B),q,deg,V,flush=True)
        j = int(np.argmin(gaps))
        B = placements(n,labels[j]) if kind==0 else labels[j]
        item = (float(gaps[j]),n,B,qs[j])
        if best[kind] is None or item[0]<best[kind][0]:
            best[kind] = item
        counts[kind] += len(qs)
        batches.append(qs)
        return gaps

    for n in range(r+3,4*r+1):
        u = uniform(r,n)
        D = {(a,s):delta(r,n,a,s)
             for a in range(1,r) for s in range(a+1,n-r+a)}
        for s in range(2,n-r+1):
            assert plus(u,D[1,s]) == uniform(r,n-s+1)
        keys, qs = [], []
        for a in range(1,r):
            for b in range(max(a+1,r-a),r):
                for s in range(a+1,n-r+a):
                    for t in range(b+1,n-r+b-(s-a)+1):
                        assert max(0,s+t-n)<=a+b-r
                        keys.append((a,s,b,t))
                        qs.append(plus(u,D[a,s],D[b,t]))
        gaps = assess(n,qs,keys,0)
        order = np.argsort(gaps,kind="stable")
        nonextendible_minima += not first_extension_possible(r,n,keys[order[0]])
        seen = {}
        seeds = 0
        for idx in order:
            key = keys[idx]
            if not first_extension_possible(r,n,key):
                continue
            B,q = placements(n,key),qs[idx]
            while True:
                cand = list(extensions(r,n,B))
                if not cand:
                    break
                next_q = []
                for c,T in cand:
                    BB = B+((c,T),)
                    qq = plus(q,D[c,T.bit_count()])
                    next_q.append(qq)
                    sig = tuple(sorted((a,V.bit_count()) for a,V in BB))
                    seen.setdefault(sig,(BB,qq))
                _,g = root_guides(next_q)
                j = int(np.argmin(g))
                B,q = B+(cand[j],),next_q[j]
                max_blocks = max(max_blocks,len(B))
            seeds += 1
            if seeds==3:
                break
        if seen:
            Bs,qqs = map(list,zip(*seen.values()))
            assess(n,qqs,Bs,1)
        if r==7 and n==10:
            if seen:
                BB,qq = max(seen.values(),key=lambda z:len(z[0]))
            else:
                j = int(order[0])
                BB,qq = placements(n,keys[j]),qs[j]
            nf,H,qdirect = direct(r,n,BB)
            assert qdirect == qq
            print("DIRECT",r,n,blocks_text(BB),"flats",nf,"H ascending",H,
                  "Q descending",qq,"Sturm",sturm(qq),flush=True)

    print("RANK",r,"pairs,distinct extension types per n",counts,
          "largest tested block count",max_blocks,
          "n with unextendible nearest pair",nonextendible_minima,flush=True)
    for label,item in zip(("PAIR","EXTENSION"),best):
        if item is not None:
            gap,n,B,q = item
            print(label,"smallest numerical adjacent magnitude ratio",gap,
                  "n",n,"blocks",blocks_text(B),"Q descending",q,
                  "exact Sturm",sturm(q),flush=True)
    cs = common_cuts(low,high)
    if None not in cs:
        mins = None
        for batch in batches:
            for q in batch:
                v = signed_values(q,cs)
                mins = v if mins is None else list(map(min,mins,v))
        print("RANK-WIDE cuts",[str(c) for c in cs],
              "exact min signed homogeneous values incl. endpoints",mins,flush=True)
    else:
        print("No rank-wide cuts found; used batch or individual certificates.",flush=True)
```
