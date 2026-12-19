```python
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

Hs = (48, 96, 192, 384, 768, 1536, 3072)
S = 4095
C = 1 << 80

@lru_cache(None)
def log_bounds(n, t):
    if n == 1:
        return 0, 0
    with localcontext() as ctx:
        ctx.prec = t + 24
        x = Decimal(n).ln()  # Decimal.ln is correctly rounded
        return (int(x.next_minus().scaleb(t).to_integral_value(rounding=ROUND_FLOOR)),
                int(x.next_plus().scaleb(t).to_integral_value(rounding=ROUND_CEILING)))

@lru_cache(None)
def rounded(B, n, den=1):
    t = max(60, B.bit_length()*30103//100000 + 16)
    while True:
        D = 10**t
        a, b = log_bounds(n, t)
        c, d = log_bounds(den, t)
        lo = (2*B*(a-d)+D)//(2*D)
        hi = (2*B*(b-c)+D)//(2*D)
        if lo == hi:
            return lo
        t += 20

def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3]

def sub(x, m, y):
    return (x[0]-m*y[0], x[1]-m*y[1], x[2]-m*y[2], x[3]-m*y[3])

def near(a, b):
    return (2*a+b)//(2*b)

def red2(x, y):
    while True:
        A = dot(x, x)
        m = near(dot(x, y), A)
        if m:
            y = sub(y, m, x)
        if 4*dot(y, y) >= 3*A:
            return x, y
        x, y = y, x

@lru_cache(None)
def pair(U, V):
    return red2((0,1,0,-U), (0,0,1,-V))

def dual_box(L, U, V, r2):
    x, y = pair(U, V)
    z = (1,0,0,L)
    while True:
        A, B, F = dot(x,x), dot(x,y), dot(y,y)
        K = A*F-B*B
        m = near(A*dot(y,z)-B*dot(x,z), K)
        if m:
            z = sub(z, m, y)
        m = near(dot(x,z), A)
        if m:
            z = sub(z, m, x)
        T, W = dot(z,z), dot(x,z)
        if 4*(A*T-W*W) >= 3*K:
            break
        x, z, y = *red2(x,z), y
        y, z = z, y
    J = dot(y,z)
    co = (F*T-J*J, A*T-W*W, K)
    det = 1 + L*L + U*U + V*V
    assert A*co[0] - B*(B*T-J*W) + W*(B*J-F*W) == det
    # z_t^2 <= ||w||^2 (Gram^{-1})_{tt} for coefficient z_t.
    return (x,y,z), tuple(isqrt(r2*c//det) for c in co), isqrt(det//max(co))

def points(basis, caps, slo, shi, E):
    if not any(caps):
        return
    x,y,z = basis
    for a,b,c in product(*(range(-n,n+1) for n in caps)):
        s = a*x[0]+b*y[0]+c*z[0]
        if not slo <= s <= shi:
            continue
        i = a*x[1]+b*y[1]+c*z[1]
        j = a*x[2]+b*y[2]+c*z[2]
        if 1 <= i < s and 1 <= j < s:
            e = a*x[3]+b*y[3]+c*z[3]
            if abs(e) <= E:
                yield s,i,j

stats = {H:[0]*5 for H in Hs}  # direct bases, screened bases, hits, CF hits, wins
bestR, bestG = {}, {}
byq = {H:[0]*33 for H in Hs}

def score(H,u,v,q,p,s,i,j):
    k = u**i*v**j
    A, T = p**s, k*q**s
    d = A-T
    M, P = min(A,T), abs(d)*p*k*q
    assert d and gcd(p,k*q)==1
    b = pow(p,-1,q)
    a = (p*b-1)//q
    conv = (p+a)**s < k*(q+b)**s and k*(2*q-b)**s < (2*p-a)**s
    stats[H][2] += 1
    stats[H][3] += conv
    stats[H][4] += M*M > P**3
    byq[H][q] += 1
    rec = (u,v,q,p,s,i,j,k,d,M,P,conv)
    R = Fraction(M*M,P**3)
    if H not in bestR or R > bestR[H][0]:
        bestR[H] = (R,rec)
    ml,mh = log_bounds(M,60)
    pl,ph = log_bounds(P,60)
    if H not in bestG or ml*bestG[H][3] > ph*bestG[H][2]:
        bestG[H] = (ml,ph,mh,pl,rec)
    elif mh*bestG[H][1] >= pl*bestG[H][0]:
        assert (M,P) == bestG[H][4][9:11]
    if M*M > P**3:
        print("WIN", rec, flush=True)

master_bases = master_hits = 0
master_min_length = None
Ecap = 3*max(Hs)+1 + 3*S
for u,v in combinations((2,3,5,7),2):
    for q in range(2,33):
        scales = {H:q**(H//3) for H in Hs}
        direct = [H for H in Hs if scales[H] < C]
        high = [H for H in Hs if scales[H] >= C]
        for p in range(q+1,min(q**3,u*v*q)):
            if gcd(p,u*v*q) != 1:
                continue
            for H in direct:
                stats[H][0] += 1
                B = scales[H]
                E = 3*H+1
                shi = min(S,2*H-1)
                L,U,V = rounded(B,p,q),rounded(B,u),rounded(B,v)
                basis,caps,_ = dual_box(L,U,V,shi**2+2*(shi-1)**2+E**2)
                for s,i,j in points(basis,caps,H,shi,E):
                    score(H,u,v,q,p,s,i,j)
            # If a fine B-lattice point exists, its C-lattice last coordinate is
            # at most (C/B)*(3H+1+(s+i+j)/2)+(s+i+j)/2 <= Ecap.
            for H in high:
                stats[H][1] += 1
            L,U,V = rounded(C,p,q),rounded(C,u),rounded(C,v)
            basis,caps,lb = dual_box(L,U,V,S*S+2*(S-1)**2+Ecap**2)
            master_bases += 1
            master_min_length = lb if master_min_length is None else min(master_min_length,lb)
            for s,i,j in points(basis,caps,high[0],S,Ecap):
                master_hits += 1
                H = max(h for h in high if h <= s)
                B = scales[H]
                if abs(s*rounded(B,p,q)-i*rounded(B,u)-j*rounded(B,v)) <= 3*H+1:
                    score(H,u,v,q,p,s,i,j)
    print("finished prime pair",u,v,flush=True)

print("coarse lattices, minimum certified nonzero length floor, coarse points, radius squared:",
      master_bases,master_min_length,master_hits,S*S+2*(S-1)**2+Ecap**2)
for H in Hs:
    print("degree interval",H,min(2*H-1,S),
          "direct bases, screened bases, hits, CF hits, wins:",*stats[H])
    if H in bestR:
        print("hits by q:",[(q,n) for q,n in enumerate(byq[H]) if n])
        print("max R and record:",*bestR[H])
        print("max gain record (u,v,q,p,s,i,j,k,d,M,P,CF):",bestG[H][4])
```
