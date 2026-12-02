```python
from math import comb
from itertools import accumulate
import sympy as sp

# Independent check from Definitions 2.4, 2.8 and 3.1 on the actual binary flats.
def binary_check():
    points = [v for v in range(1,64) if (v & 12) == 0 or (v & 48) == 0]
    spans = {1}  # Bit v records the vector v, including zero.
    for p in points:
        new = set()
        for w in spans:
            if (w >> p) & 1:
                continue
            z, t = w, w
            while t:
                bit = t & -t
                t ^= bit
                z |= 1 << ((bit.bit_length()-1) ^ p)
            new.add(z)
        spans.update(new)
    flats = sorted(spans, key=lambda w:(w.bit_count(),w))
    n = len(flats)
    rk = [w.bit_count().bit_length()-1 for w in flats]
    up = [[j for j in range(i+1,n) if w & flats[j] == w]
          for i,w in enumerate(flats)]
    down = [[] for _ in flats]
    for i,js in enumerate(up):
        for j in js:
            down[j].append(i)
    H = {n-1:[1]}
    for i in reversed(range(n-1)):
        h = [0]*(6-rk[i])
        mu = {i:1}
        for j in up[i]:
            k = rk[j]-rk[i]
            a = [0]*(k+1)
            for w in down[j]:
                if w in mu:
                    a[rk[w]-rk[i]] += mu[w]
            mu[j] = a[k] = -sum(a)
            # a contains chi^rev; multiply by (-1)^k and divide by x-1.
            b = [(-1)**(k+1)*c for c in accumulate(a[:-1])]
            for v,c in enumerate(b):
                for u,z in enumerate(H[j]):
                    h[u+v] += c*z
        H[i] = h
    return len(points), [rk.count(i) for i in range(7)], H[0]

n, layers, direct = binary_check()
print("Direct binary (m=2) definitions: points, rank layers, H:",n,layers,direct,flush=True)
assert direct == [2048,34952,120230,120230,34952,2048]

def gamma(h):
    a = h.copy()
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        c = a[k]
        g.append(c)
        for j in range(D-2*k+1):
            a[k+j] -= c*comb(D-2*k,j)
    assert not any(a)
    return g

y = sp.Symbol("y")
def sturm(g):
    P = sp.Poly.from_list(g[::-1], y, domain=sp.ZZ).primitive()[1]
    while True:
        rows = [P,P.diff().primitive()[1]]
        while rows[-1].degree() > 0:
            a,b = rows[-2:]
            c = -a.prem(b if b.LC()>0 else -b)
            if c.is_zero:
                break
            rows.append(c.primitive()[1])
        if rows[-1].degree() == 0:
            break
        P = P.exquo(rows[-1]).primitive()[1]
    def var(seq):
        s = [v > 0 for v in seq if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return P.degree(),var([p.LC()*(-1)**p.degree() for p in rows]),var([p.TC() for p in rows])

def scan(q,M):
    G = [[1]]
    for i in range(1,M+1):
        G.append([1]+[G[-1][j-1]+q**j*G[-1][j] for j in range(1,i)]+[1])
    powers = [q**k for k in range(4*M+1)]
    H = {(0,0,0):[1]}
    for i in range(M+1):
        for j in range(i+1):
            for d in range(3):
                r = i+j+d
                if not r:
                    continue
                # Proposition 2.5(ii): only coefficients up to the middle are needed.
                cap = (r-1)//2
                diff = [0]*(cap+1)
                for u in range(i+1):
                    for v in range(j+1):
                        gg = G[i][u]*G[j][v]
                        for e in range(d+1):
                            k = r-u-v-e
                            if not k:
                                continue
                            w = gg*G[d][e]*powers[e*(i-u+j-v)]
                            if k%2 == 0:
                                w = -w
                            a = H[max(u,v),min(u,v),e]
                            b = min(len(a),cap+1)
                            split = min(b,max(0,cap-k))
                            for z in range(split):
                                wz = w*a[z]
                                diff[z] += wz
                                diff[z+k+1] -= wz
                            for z in range(split,b):
                                diff[z] += w*a[z]
                low = list(accumulate(diff))
                h = low + (low[::-1] if r%2==0 else low[:-1][::-1])
                H[i,j,d] = h
                if q==2 and (i,j,d)==(2,2,2):
                    assert h==direct
                if i==j and d==2 and i>=11:
                    g = gamma(h)
                    assert g[0]==q**(i*i+3*i+1) and min(g)>0
                    cert = sturm(g)
                    if cert!=(i,i,0):
                        print("exception: m,q, squarefree degree,V(-inf),V(0):",i,q,cert,
                              "gamma:",g,"H:",h,flush=True)
                        return False
                    if i%4==0 or i==M:
                        print("q",q,"all m=11..%d with Sturm (m,m,0)" % i,flush=True)
    return True

for q,M in [(2,32),(3,28),(5,24),(8,24),(16,22),(31,20),(64,20)]:
    if not scan(q,M):
        break
```
