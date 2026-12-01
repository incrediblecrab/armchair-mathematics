```python
from math import comb
from sympy import ZZ, Poly, symbols
from sympy.polys.rings import ring

R, p, q = ring("p,q", ZZ)
U, u = ring("u", ZZ)
t = symbols("t")

def gaussian_table(s, n):
    rows = [[R.one]]
    for m in range(1, n+1):
        prev = rows[-1]
        rows.append([R.one] + [prev[k-1] + s**k * prev[k]
                               for k in range(1, m)] + [R.one])
    return rows

def gamma(a, b):
    d = a+b-1
    Bp, Bq = gaussian_table(p,b), gaussian_table(q,a)
    levels = [[(0,0)]] + [[(k-j,j) for j in range(1,b+1) if 0 <= k-j <= a]
                            for k in range(1,d+1)]
    edges = {(i,j,l): [((I,J), Bq[a-i][I-i] *
                       (Bp[b-j][J-j] - int(j == 0 and J == 1)) *
                       q**((a-I)*(J-j)))
                       for I,J in levels[l] if I >= i and J >= j]
             for k in range(d) for i,j in levels[k] for l in range(k+1,d+1)}
    ends, h = [{(0,0):R.one}], [R.one]
    for m in range(1,1<<d):
        k = m.bit_length()
        v = {}
        for (i,j),c in ends[m ^ (1<<(k-1))].items():
            for ij,w in edges[i,j,k]:
                v[ij] = v.get(ij,R.zero) + c*w
        ends.append(v)
        h.append(sum(v.values(), R.zero))
    for k in range(d):
        for m in range(1<<d):
            if m & (1<<k):
                h[m] = h[m] - h[m ^ (1<<k)]
    G = [R.zero for _ in range(d//2+1)]
    for s in range(1<<(d-1)):
        if not s & (s<<1):
            G[s.bit_count()] += h[((1<<d)-1)^s]
    return [dict((ij,int(c)) for ij,c in f.items()) for f in G]

def disc(G):
    n = len(G)-1
    # Pack only p. The L1 norm of the discriminant numerator below is
    # at most 2^16 * M^(2n-2), so signed base digits are unambiguous.
    M = max(sum(map(abs,f.values())) for f in G)
    bits = 20 + (2*n-2)*M.bit_length()
    base = 1<<bits
    packed = []
    for f in G:
        v = {}
        for (i,j),c in f.items():
            v[j,] = v.get((j,),0) + (c << (bits*i))
        packed.append(U.from_dict(v))
    den = 1
    if n == 2:
        c,b,a = packed
        D = b*b - 4*a*c
    elif n == 3:
        d,c,b,a = packed
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    else:
        e,d,c,b,a = packed
        I = 12*a*e - 3*b*d + c*c
        J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
        D, den = 4*I**3 - J**2, 27
    out = {}
    for (j,),v in D.items():
        i,v = 0,int(v)
        while v:
            c = v % base
            if c >= base//2:
                c -= base
            if c:
                assert c % den == 0
                out[i,j] = c//den
            v = (v-c) >> bits
            i += 1
    return out

def ev(f,P,Q):
    return sum(c*P**i*Q**j for (i,j),c in f.items())

def shifted(f,k):
    # First q=p^k+v, then p=2+w. Rows are indexed by powers of v.
    jmax = max(j for i,j in f)
    imax = max(i+k*j for i,j in f)
    rows = [[0]*(imax+1) for _ in range(jmax+1)]
    C = [[comb(j,l) for l in range(j+1)] for j in range(jmax+1)]
    for (i,j),c in f.items():
        for l,h in enumerate(C[j]):
            rows[l][i+k*(j-l)] += c*h
    for row in rows:
        while row and row[-1] == 0:
            row.pop()
        for i in range(len(row)-2,-1,-1):
            for j in range(i,len(row)-1):
                row[j] += 2*row[j+1]
    return rows

def stats(rows):
    nz = [c for row in rows for c in row if c]
    return (len(nz),sum(c<0 for c in nz),min(nz),rows[0][0])

print("D stats: (nonzero coefficient count, negative count, minimum nonzero, constant)")
for a in (2,3,4):
    for b in (3,4,5):
        G = gamma(a,b)
        D = disc(G)
        for P,Q in [(2,2),(3,9),(7,11)]:
            v = [ev(f,P,Q) for f in G]
            if (a,b,P,Q) == (2,3,2,2):
                assert v == [630,2938,858]
            assert ev(D,P,Q) == Poly.from_list(v[::-1],t).discriminant()
        rows = shifted(D,1)
        s = stats(rows)
        gs = [stats(shifted(f,1)) for f in G]
        print((a,b),"degrees D in (p,q)",(max(i for i,j in D),max(j for i,j in D)),
              "q=p+v:",s,"G min nonzero / min constant:",
              min(h[2] for h in gs),min(h[3] for h in gs),flush=True)
        if s[1] or any(h[1] for h in gs):
            gs2 = [stats(shifted(f,2)) for f in G]
            print("  q=p:",stats(rows[:1]),"q=p^2+v:",stats(shifted(D,2)),
                  "G min for q=p^2+v:",min(h[2] for h in gs2),flush=True)
```
