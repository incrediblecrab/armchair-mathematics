```python
from math import comb, factorial
from collections import defaultdict

# Exact short rows by Young branching, with the empty permutation included.
P = [[1]]
tab = {(): 1}
for s in range(1, 25):
    nxt = defaultdict(int)
    for mu, f in tab.items():
        for j in range(len(mu)+1):
            if 0 < j < len(mu) and mu[j-1] == mu[j]:
                continue
            a = list(mu) + ([0] if j == len(mu) else [])
            a[j] += 1
            nxt[tuple(a)] += f
    row = [0]*(s+1)
    for lam, f in nxt.items():
        row[lam[0]] += f*f
    assert sum(row) == factorial(s)
    P.append(row)
    tab = nxt

def short(s, i):
    return P[s][i] if 0 <= i <= s else 0

def moments(k, N):
    # Write I_j(2z)/I_0(2z) in y=1/z, v=I_1(2z)/I_0(2z).
    hs = [{(0,0): 1}, {(0,1): 1}]
    for j in range(1, k-1):
        p = defaultdict(int, hs[-2])
        for (h,b), c in hs[-1].items():
            p[h+1,b] -= j*c
        hs.append({e:c for e,c in p.items() if c})
    # Subset determinant of [I_|a-b| / I_0].
    dp = {0: {(0,0): 1}}
    for a in range(k):
        nxt = {}
        for mask, p in dp.items():
            for col in range(k):
                if mask >> col & 1:
                    continue
                q = nxt.setdefault(mask | (1 << col), defaultdict(int))
                sign = (-1)**((mask >> (col+1)).bit_count())
                for (u,v), e in hs[abs(a-col)].items():
                    f = sign*e
                    for (h,b), c in p.items():
                        q[h+u,b+v] += c*f
        dp = {mask:{e:c for e,c in p.items() if c} for mask,p in nxt.items()}
    terms = dp[(1<<k)-1]
    H = max(h for h,b in terms)
    # F[r][b] = r! [z^r] I_0(2z)^(k-b) I_1(2z)^b.
    F = [[1]+[0]*k]
    for r in range(1, 2*N+H+1):
        prev = F[-1] + [0]
        cur = []
        for b in range(k+1):
            x, rem = divmod(2*r*((k-b)*prev[b+1]+b*prev[b-1]), r+b)
            assert rem == 0
            cur.append(x)
        F.append(cur)
    out = []
    for n in range(N+1):
        mul = [1]*(H+1)
        for h in range(H-1,-1,-1):
            mul[h] = (2*n+h+1)*mul[h+1]
        num = sum(c*F[2*n+h][b]*mul[h] for (h,b),c in terms.items())
        val, rem = divmod(num, comb(2*n,n)*mul[0])
        assert rem == 0 and val > 0
        out.append(val)
    return out

N = 680
C = [[1]+[0]*N] + [moments(k,N) for k in range(1,11)]
for k in range(11):
    for s in range(25):
        assert C[k][s] == sum(P[s][:k+1])

def p(s,i):
    if i < 1:
        return int(s == i == 0)
    return C[i][s] - C[i-1][s]

def moment_tests(n, m, d):
    k = d-1
    V,W = C[k],C[k-1]
    G = V[n+1]-V[n]
    R = W[n+1] + sum(short(m,i)*C[d-i][n] for i in range(2,min(k,m)+1))
    return G, R, V[n+1], (k-1)**2*V[n]

def first_moment(m,d):
    for n in range(m,N):
        G,R,v,w = moment_tests(n,m,d)
        if G >= R and v >= w:
            return n, (10**6*G//R, 10**6*v//w)
    return None

def exactD(m,n,d):
    return sum(short(m-1,i)*p(n+1,d-i)-short(m,i)*p(n,d-i)
               for i in range(1,min(m,d-1)+1))

print("m=11: (d, first propagated moment pass, floor(10^6 * ratios G/R and Vnext/(wV)))")
for d in range(3,12):
    print(d, first_moment(11,d))

end = {2:11,3:41990,4:25196,5:8402,6:121,7:88,8:55,9:23,10:18}
pos = zero = 0
worst = None
for d in range(2,11):
    cut = end[d] if d == 2 else min(end[d], first_moment(11,d)[0])
    for n in range(11,cut):
        z = exactD(11,n,d)
        assert z >= 0, (11,n,d,z)
        pos += z>0
        zero += z==0
        worst = min(worst or (z,n,d), (z,n,d))
# At d>=11, u=1 no longer depends on ell. When A>B, the opposite
# endpoint increases in ell, so it suffices to use ell=max(1,11-i).
for i in range(1,12):
    A,B,Z = short(10,i),short(10,i-1),short(11,i)
    ell = max(1,11-i)
    assert 19*A+B >= Z
    assert A <= B or ell*A+(20-ell)*B >= Z
for n in range(11,19):
    for d in range(11,12+n):
        z = sum(short(10,i)*short(n+1,d-i)-short(11,i)*short(n,d-i)
                for i in range(1,12))
        assert z>=0, (11,n,d,z)
        pos += z>0
        zero += z==0
        if z:
            worst = min(worst or (z,n,d), (z,n,d))
print("m=11 residual positives, zeros, smallest positive (D,n,d):",pos,zero,worst)

# The same exact moments can settle the d=11 strip for OTHER short sides.
cert = []
for k in range(2,11):
    V,W = C[k],C[k-1]
    q = k*k*(k-1)**2
    H = lambda s: V[s-1]*V[s+1]-V[s]**2
    B = lambda s: V[s-1]*W[s+1]+V[s+1]*W[s-1]
    T = next(s for s in range(2,N-1) if H(s)>=B(s) and H(s+1)>=q*H(s))
    lastfail = max((s for s in range(k,T) if p(s-1,k)*p(s+1,k)<p(s,k)**2),
                   default=k-1)
    cert.append(lastfail+1)
    print("k, joint center, first permanent p-logconvex center:",k,T,lastfail+1)
    if k==10:
        print("k=10 joint center ratio floors x10^9:",
              10**9*H(T)//B(T), 10**9*H(T+1)//(q*H(T)))
T = max(cert)
print("d=11 all m>=",T,"pass by symmetric convexity")
assert T <= 25
pos = zero = 0
worst = None
for m in range(2,T):
    cut, ratios = first_moment(m,11)
    print("d=11, m, moment cutoff:",m,cut)
    for n in range(m,cut):
        z = exactD(m,n,11)
        assert z>=0, (m,n,11,z)
        pos += z>0
        zero += z==0
        if z:
            worst = min(worst or (z,m,n), (z,m,n))
print("d=11 finite strip positives, zeros, smallest positive (D,m,n):",pos,zero,worst)
```
