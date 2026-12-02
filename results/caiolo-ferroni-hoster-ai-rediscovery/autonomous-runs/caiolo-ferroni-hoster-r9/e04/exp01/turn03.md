```python
from itertools import combinations
from math import comb
from time import monotonic
from collections import Counter

# Start with projective points whose last nonzero coordinate lies in cells C.
# Add m_a independent generic points on each of two nested coordinate spaces
# D_a, over a transcendental extension of F_q. Finally truncate to rank r.
# Encode polynomials in q-2 as signed digits, not floating-point evaluations.
BASE = 1 << 192
Q = BASE + 2

def template(n, r, dims, C):
    top = (1 << n)-1
    pref = [(1 << d)-1 for d in dims]
    assert all(C >> (d-1) & 1 for d in (*dims,n))
    states = []
    for w in range(top):
        if w and not C >> (w.bit_length()-1) & 1:
            continue
        gaps = [d-(w & p).bit_count() for d,p in zip(dims,pref)]
        for a in range(gaps[0]) if gaps[0] else (-1,):
            for b in range(gaps[1]) if gaps[1] else (-1,):
                ka,kb = max(0,a),max(0,b)
                if gaps[1] and ka+kb >= gaps[1]:
                    continue
                rank = w.bit_count()+ka+kb
                if rank < r:
                    states.append((rank,w,a,b))
    states.sort()
    states.append((r,top,-1,-1))
    rows = []
    for j,(s,v,c,d) in enumerate(states):
        row = []
        for i,(t,w,a,b) in enumerate(states[:j]):
            if t >= s or w & v != w:
                continue
            if (c >= 0 and not 0 <= a <= c) or (d >= 0 and not 0 <= b <= d):
                continue
            e = sum(((v^w) & ((1 << k)-1)).bit_count()
                    for k in range(n) if w >> k & 1)
            mul = (comb(c,a) if c >= 0 else 1)*(comb(d,b) if d >= 0 else 1)
            row.append((i,e,mul,max(0,a) if c < 0 else 0,max(0,b) if d < 0 else 0))
        rows.append(row)
    return [s[0] for s in states],rows

def evaluate(L, q, m, l, kernel=False):
    ranks,rows = L
    r = ranks[-1]
    pw = [q**e for e in range(1+max(e for row in rows for _,e,_,_,_ in row))]
    ca = [comb(m,k) for k in range(8)]
    cb = [comb(l,k) for k in range(8)]
    down = [[(i,pw[e]*(u*ca[a]*cb[b])) for i,e,u,a,b in row if ca[a] and cb[b]]
            for row in rows]
    lo = [1]
    for row in down[1:]:
        lo.append(-sum(z*lo[i] for i,z in row))
    hi = [0]*len(rows)
    hi[-1] = 1
    for j in reversed(range(len(rows))):
        for i,z in down[j]:
            hi[i] -= z*hi[j]
    assert hi[0] == lo[-1]
    N = (-1)**r*hi[0]
    A = [sum((-1)**r*lo[j]*hi[j] for j,t in enumerate(ranks) if t == k)
         for k in range(1,r-1)]
    pairs = [(a,b) for a in range(1,r-1) for b in range(a+2,r-1)]
    B = {}
    for a in sorted(set(a for a,b in pairs)):
        v = [0]*len(rows)
        for j,t in enumerate(ranks):
            if t == a:
                v[j] = lo[j]
            elif a < t <= r-2:
                v[j] = -sum(z*v[i] for i,z in down[j])
        for _,b in (p for p in pairs if p[0] == a):
            B[a,b] = sum((-1)**r*v[j]*hi[j] for j,t in enumerate(ranks) if t == b)
    if kernel:
        f = [[1]+[0]*r]
        for j,row in enumerate(down[1:],1):
            h = [0]*(r+1)
            for i,z in row:
                d = ranks[j]-ranks[i]
                z *= -(-1)**d
                for a in range(ranks[i]+1):
                    for b in range(d+1):
                        h[a+b] += z*f[i][a]
            f.append(h)
        h = f[-1][:]
        for i,z in down[-1]:
            d = r-ranks[i]
            for a in range(ranks[i]+1):
                h[a+d] += (-1)**d*z*f[i][a]
        g = (N,sum(A)-(r-2)*N,sum(z-A[a-1]-A[b-1]+N for (a,b),z in B.items()))
        assert h == [sum(z*comb(r-1-2*k,j-k) for k,z in enumerate(g)
                         if 0 <= j-k <= r-1-2*k) for j in range(r+1)]
        return N,A,B,g,g[1]**2-4*N*g[2],h[:-1]
    return (N,*A,*[B[p] for p in pairs])

def differences(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(seq,seq[1:])]
    return out

def extend(seq, length):
    coeff = differences(seq)
    return seq+[tuple(sum(comb(j,k)*v[h] for k,v in enumerate(coeff))
                      for h in range(len(seq[0]))) for j in range(len(seq),length)]

def digits(x, degree):
    out = []
    for _ in range(degree+1):
        a = x % BASE
        if a >= BASE//2:
            a -= BASE
        out.append(a)
        x = (x-a)//BASE
    assert x == 0
    return out

def certify(n,r,dims,C):
    L = template(n,r,dims,C)
    d,e = dims
    pairs = [(a,b) for a in range(1,r-1) for b in range(a+2,r-1)]
    # Each flag chooses at most d_a-1 elements of group a before that
    # whole group is forced. Thus every input has degree <= d_a-1 in m_a.
    grid = [extend([evaluate(L,Q,i,j) for j in range(e)],2*e-1) for i in range(d)]
    grid = list(zip(*(extend(list(col),2*d-1) for col in zip(*grid))))
    ss = [[tuple(V[a]*V[b]-V[0]*V[r-1+k] for k,(a,b) in enumerate(pairs))
           for V in row] for row in grid]
    # Newton coefficients in m,l, ordinary coefficients in q-2.
    table = [differences(list(col)) for col in zip(*(differences(row) for row in ss))]
    bad = []
    nz = [0]*len(pairs)
    mins = [None]*len(pairs)
    for j,col in enumerate(table):
        for i,V in enumerate(col):
            for p,x in enumerate(V):
                co = digits(x,n*(n-1))
                if min(co) < 0:
                    bad.append((pairs[p],i,j,co.index(min(co)),min(co)))
                nz[p] += sum(t != 0 for t in co)
                if any(co):
                    z = min(t for t in co if t)
                    mins[p] = z if mins[p] is None else min(mins[p],z)
    assert all(digits(v,n*(n-1))[0] > 0 for v in table[0][0])
    # At every interpolation node, unsigned chain counts at q=3 bound
    # coefficient l1 norms after q=2+u. Each maximal chain is specified
    # by an ordered basis, and has at most 2^(r-1) subchains.
    points = (3**n-1)//2+2*(d-1)+2*(e-1)
    bound = 2**(1+2*(d+e-2))*(2**(r-1)*points**r)**2
    assert bound < BASE//2
    # Verify away from the interpolation grid using the incidence kernel.
    m,l,q = d+2,e+3,5
    N,A,B,g,D,h = evaluate(L,q,m,l,True)
    sl = tuple(A[a-1]*A[b-1]-N*B[a,b] for a,b in pairs)
    for p,s in enumerate(sl):
        actual = sum(comb(l,j)*comb(m,i)*sum(z*(q-2)**k for k,z in enumerate(digits(V[p],n*(n-1))))
                     for j,col in enumerate(table) for i,V in enumerate(col))
        assert actual == s
    if bad:
        for q in (2,3,7,31,257):
            for m,l in ((0,0),(1,3),(30,1),(1,30),(q,q*q),(q*q,q),(q**4,q**2),(q**2,q**4)):
                N,A,B,g,D,h = evaluate(L,q,m,l,True)
                sl = {p:A[p[0]-1]*A[p[1]-1]-N*z for p,z in B.items()}
                if min(sl.values()) < 0:
                    print("NEGATIVE SLACK",n,r,dims,C,q,m,l,N,A,B,sl,g,D,h,flush=True)
                    if D < 0:
                        raise SystemExit
                    break
            else:
                continue
            break
    return nz,mins,min(bad, key=lambda x:x[-1]) if bad else None,(sl,g,D,h)

start = monotonic()
tot = Counter()
for n,r in ((5,5),(6,6),(6,5),(7,6),(7,5)):
    minima, terms, failed, count = {},0,[],0
    for dims in combinations(range(2,n+1),2):
        mandatory = sum(1 << (d-1) for d in set((*dims,n)))
        for C in sorted({(1 << n)-1,mandatory,((1 << n)-1)^1}):
            nz,mins,bad,chk = certify(n,r,dims,C)
            count += 1
            terms += sum(nz)
            for k,v in enumerate(mins):
                minima[k] = min(minima.get(k,v),v)
            if bad:
                failed.append((dims,C,bad))
            if dims == (2,n-1) and C == mandatory:
                print("checkpoint n,r,dims,C; q=5,m=d+2,l=e+3; slacks,gamma,D,H*",
                      n,r,dims,C,chk,flush=True)
            if monotonic()-start > 240:
                break
        if monotonic()-start > 240:
            break
    print("n,r,templates,nonzero coefficients,minimum nonzero by pair,templates with negative coefficients",
          n,r,count,terms,minima,len(failed),"first failures",failed[:3],flush=True)
    if monotonic()-start > 240:
        break
```
