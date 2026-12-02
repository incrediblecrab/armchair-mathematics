```python
from math import comb, gcd
from fractions import Fraction
from collections import Counter

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def add_product(out, p, q, scale=1):
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += scale*a*b

def primitive(p):
    p = trim(p)
    g = gcd(*p) if p else 1
    return [v//g for v in p]

def sturm(g):
    p = g[:]
    zeros = 0
    while p and not p[0]:
        zeros += 1
        p.pop(0)
    assert p
    p = primitive(p)
    degree = len(p)-1
    seq = [p]
    b = primitive([i*p[i] for i in range(1,len(p))])
    while b:
        seq.append(b)
        a = p[:]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c, lead = a[-1], b[-1]
            a = [abs(lead)*v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= (1 if lead > 0 else -1)*c*v
            a = primitive(a)
        p, b = b, [-v for v in a]
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    variations3 = (variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
                   variations([s[0] for s in seq]),
                   variations([s[-1] for s in seq]))
    return zeros, degree-(len(seq[-1])-1), variations3

# W[l] is the signed stable-set polynomial of l consecutive unoccupied
# ranks in a flag: each marked rank weighs t, each unmarked rank weighs -1.
W = [[1], [-1,1]]
for l in range(2,18):
    w = [0]*(l+1)
    for i,v in enumerate(W[-1]):
        w[i] -= v
    for i,v in enumerate(W[-2]):
        w[i+1] -= v
    W.append(trim(w))

def flag_sum(r, row, D, final):
    out = [0]*(r+1)
    for typ, n in row.items():
        rank, poly = D[typ]
        gap = r-rank-1
        assert gap >= 0
        # Theorem 4.9 forbids marking rank R-1 in the final gap.
        restricted = final and gap > 0
        add_product(out, poly, W[gap-1 if restricted else gap], -n if restricted else n)
    return trim(out)

def geometry(q, A=9, J=16):
    N = [(q**h-1)//(q-1) for h in range(A+1)]
    G = [[1]]
    for h in range(1,A+1):
        G.append([1]+[G[h-1][i-1]+q**i*G[h-1][i] for i in range(1,h)]+[1])
    span = []
    for h in range(A+1):
        span.append([comb(N[h],j)-sum(G[h][i]*span[i][j] for i in range(h))
                     for j in range(J+1)])
        assert min(span[h]) >= 0
    return N,G,span

def projective_row(h,r,k,N,G,span):
    row = {}
    for j in range(r):
        n = sum(G[h][i]*span[i][j] for i in range(max(0,j-k+1),h+1))
        if n:
            row['b',j] = n
    for i in range(h):
        if N[i]-i >= k and i+k < r:
            row['p',i] = G[h][i]
    return row

def to_chow(g,r):
    H = [0]*r
    for i,v in enumerate(g):
        for j in range(r-2*i):
            H[i+j] += v*comb(r-1-2*i,j)
    return H

def kernel_inversion(r,toprow,rows,D):
    # Entry (v,u) is the sum over all lower flats of type u in a
    # fixed upper flat of type v. This convention reverses products.
    types = sorted(toprow, key=lambda u:D[u][0])+[('top',r)]
    rank = [D[u][0] for u in types[:-1]]+[r]
    n = len(types)
    Z = [[0]*n for _ in types]
    M = [[0]*n for _ in types]
    H = [[1]]
    for j,u in enumerate(types):
        row = toprow if j == n-1 else rows[u]
        Z[j][j] = M[j][j] = 1
        for i in range(j):
            Z[j][i] = row.get(types[i],0)
            M[j][i] = -sum(Z[j][p]*M[p][i] for p in range(i,j)) if i == j-1 else 0
        # All entries of the zeta row must be known before inverting it.
        for i in range(j):
            M[j][i] = -sum(Z[j][p]*M[p][i] for p in range(i,j))
        if j == 0:
            assert u == ('b',0)
            continue
        out = [0]*rank[j]
        for i in range(j):
            if not Z[j][i]:
                continue
            delta = rank[j]-rank[i]
            chi = [0]*(delta+1)
            for p in range(i,j+1):
                if Z[j][p] and M[p][i]:
                    chi[rank[p]-rank[i]] += Z[j][p]*M[p][i]
            assert sum(chi) == 0
            acc, K = 0, []
            for v in chi[:-1]:
                acc -= (-1)**delta*v
                K.append(acc)
            add_product(out,H[i],K)
        H.append(out)
    return H[-1]

probe = {
    5:[(1,4)], 6:[(25,256)], 7:[(11,256),(19,32)],
    8:[(5,256),(1,4)], 9:[(9,2048),(17,128),(31,32)],
    10:[(9,2048),(19,256),(7,16)],
    11:[(9,4096),(23,512),(1,4),(23,16)],
    12:[(17,16384),(7,256),(5,32),(11,16)]
}
def scaled_eval(g,a,b):
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

counts, signatures, probe_misses = Counter(), Counter(), Counter()
quad_min, hits, samples = {}, [], []
for q in (2,3,4,8,16,64):
    N,G,span = geometry(q)
    for k in range(1,9):
        D,rows = {('b',0):(0,[1])}, {('b',0):{}}
        for j in range(1,17):
            row = {('b',i):comb(j,i) for i in range(j)}
            rows['b',j] = row
            D['b',j] = j,flag_sum(j,row,D,False)
        for a in range(1,10):
            cap = min(N[a],a+k)
            for R in range(5,cap+1) if a >= 3 else ():
                row = projective_row(a,R,k,N,G,span)
                g = flag_sum(R,row,D,True)
                zero,sq,(vm,v0,vp) = sturm(g)
                neg = vm-v0
                pars = (a,k,q,R)
                counts[R] += 1
                m = (R-1)//2
                signatures[(len(g)-1-m,zero,sq-m,vm-m,v0,vp)] += 1
                if R in probe and any((-1)**i*scaled_eval(g,b,c) <= 0
                                      for i,(b,c) in enumerate(probe[R],1)):
                    probe_misses[R] += 1
                if R in (5,6) and len(g) == 3 and g[0]*g[2]:
                    ratio = Fraction(g[1]**2,4*g[0]*g[2])
                    if R not in quad_min or ratio < quad_min[R][0]:
                        quad_min[R] = ratio,pars,g
                sample = pars in ((4,1,2,5),(4,2,3,6))
                if neg != sq or sample:
                    H = kernel_inversion(R,row,rows,D)
                    assert H == to_chow(g,R), (pars,H,g)
                    result = (pars,g,H,(zero,sq,vm,v0,vp))
                    if neg != sq:
                        hits.append(result)
                        print("CERTIFIED DEFICIT",result,flush=True)
                    if sample:
                        samples.append(result)
            if a < 9 and N[a]-a >= k:
                r = a+k
                row = projective_row(a,r,k,N,G,span)
                rows['p',a] = row
                D['p',a] = r,flag_sum(r,row,D,False)

print("parameter order (a,k,q,R)")
print("total",sum(counts.values()),"by rank",sorted(counts.items()))
print("signature (deg-m, zero multiplicity, sqfree degree-m, V(-inf)-m, V(0), V(+inf))",
      dict(signatures))
print("common-probe misses by rank",dict(probe_misses))
print("minimum quadratic ratios",quad_min)
print("independent inversion samples",samples)
print("certified deficits",len(hits))
```
