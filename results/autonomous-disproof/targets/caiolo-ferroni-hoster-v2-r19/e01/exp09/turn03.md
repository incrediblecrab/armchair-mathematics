```python
from itertools import product
from math import comb, prod
from collections import Counter, defaultdict

T = sorted((v for v in product(range(6), repeat=3) if sum(v) <= 5), key=sum)
S = [s for s in range(16) if not (s & (s << 1))]
wt = [[sum((-1)**((31^s).bit_count()-m.bit_count())
           for s in S if not (s&m) and s.bit_count()==l)
       for l in range(3)] for m in range(32)]

def numerators(q, majorant=False):
    # Polynomials in U=q^a, V=q^(b-a), W=q^c, scaled by D_5.
    G = [[int(i==0) for i in range(6)] for n in range(6)]
    for n in range(1,6):
        for i in range(1,n+1):
            G[n][i] = G[n-1][i-1] + q**i*G[n-1][i]
    D = [prod(q**i-q**j for j in range(i)) for i in range(6)]
    P = [[1]]
    for i in range(5):
        row = P[-1]
        h = q**i if majorant else -q**i
        P.append([x+h*y for x,y in zip([0]+row,row+[0])])
    g = [defaultdict(int) for _ in range(3)]
    flags = {}
    for i,j,k in T:
        r = i+j+k
        f = {0:1}
        for (u,v,w),old in flags.items():
            s = u+v+w
            if not 0<s<r or u>i or v>j or w>k:
                continue
            n = G[i][u]*G[j][v]*G[k][w]*q**((k-w)*(u+v))
            for m,val in old.items():
                key = m | (1<<(s-1))
                f[key] = f.get(key,0)+n*val
        flags[i,j,k] = f
        scale,rem = divmod(D[5],D[i]*D[j]*D[k]*q**(k*(i+j)))
        assert rem==0
        # As a polynomial in q, scale is q^(10-bin(r,2)+ij) times
        # the Gaussian multinomial [r;i,j,k] times prod_{r<h<=5}(q^h-1).
        # Thus its coefficients after q=2+z are nonnegative.
        bit = 1<<(r-1) if r else 0
        L = [scale*sum(val*(abs(wt[m|bit][l]) if majorant else wt[m|bit][l])
                       for m,val in f.items()) for l in range(3)]
        for x,y,z in product(range(i+1),range(j+1),range(k+1)):
            e = (x+y,y,i+j+z)
            c = P[i][x]*P[j][y]*P[k][z]
            for l in range(3):
                g[l][e] += c*L[l]
    return g

def discriminant(g):
    d = defaultdict(int)
    for l,m,factor in ((1,1,1),(0,2,-4)):
        for (i,j,k),v in g[l].items():
            for (p,s,t),w in g[m].items():
                d[i+p,j+s,k+t] += factor*v*w
    return {e:v for e,v in d.items() if v}

# Bound the coefficient l1 norm after ALL substitutions, using q=3
# (z=1), and setting every nonnegative tail variable equal to 1.
upper = (2*3**3, 2*3**4, 2*3**5)
A = [sum(v*prod(h**i for h,i in zip(upper,e)) for e,v in row.items())
     for row in numerators(3,True)]
bound = A[1]**2+4*A[0]*A[2]
bits = (2*bound+1).bit_length()
B = 1<<bits
Q = B+2
d = discriminant(numerators(Q))
powers = [Q**i for i in range(51)]

def sub(d,axis,n,tail):
    out = defaultdict(int)
    for e,v in d.items():
        h=e[axis]
        v*=powers[n*h]
        for j in range(h+1 if tail else 1):
            out[e[:axis]+(j,)+e[axis+1:]] += comb(h,j)*v
    return {e:v for e,v in out.items() if v}

def unpack(v):
    c = []
    while v:
        r = v & (B-1)
        if 2*r >= B:
            r -= B
        assert abs(r)<=bound
        c.append(r)
        v = (v-r)>>bits
    return c or [0]

def certify(c,strict):
    if min(c)>=0 and (not strict or c[0]>0):
        return "Taylor at 2"
    n = len(c)-1
    for s in (1,2,4,8,16):
        # z=s*t/(1+t) on [0,s), and z=s+t on [s,infinity).
        left = [sum(c[j]*s**j*comb(n-j,i-j) for j in range(i+1))
                for i in range(n+1)]
        right = [sum(c[j]*s**(j-i)*comb(j,i) for j in range(i,n+1))
                 for i in range(n+1)]
        if min(left+right)>=0 and (not strict or min(left[0],right[0])>0):
            return "split at "+str(2+s)
    return "unresolved"

checks = Counter()
bad = []
box_count = maxdeg = 0
zero = (0,0,0)
for a in range(1,4):
    p = sub(d,0,a,a==3)
    for h in range(5):
        t = sub(p,1,h,h==4)
        # a=3 and h=4 denote tails. If either is a tail, already 2a+h+1>=7.
        lo = max(1,7-2*a-h)
        C = max(2,lo)
        for c in range(lo,C+1):
            f = sub(t,2,c,c==C)
            box_count += 1
            assert zero in f
            for e,v in f.items():
                coeff = unpack(v)
                maxdeg = max(maxdeg,len(coeff)-1)
                result = certify(coeff,e==zero)
                checks[result] += 1
                if result=="unresolved":
                    bad.append(((a,h,c),e,len(coeff)-1,min(coeff),coeff[0]))
            if (a,h,c)==(1,0,5):
                const=unpack(f[zero])[0]
                M=prod(2**5-2**j for j in range(5))
                assert const==25299211517952*M*M
                print("Independent fixed-dimension endpoint matches:",const//M**2)

print("Boxes covering all dimensions, packed digit bits, max q-degree:",box_count,bits,maxdeg)
print("Coefficient-polynomial sign certificates on all real q >= 2:",dict(checks))
print("Unresolved (box in a,b-a,c; tail monomial; degree; least coeff; constant):",bad[:8])
if not bad:
    print("ALL DIMENSIONS AND ALL PRIME POWERS: Delta > 0 throughout the proposed family.")
```
