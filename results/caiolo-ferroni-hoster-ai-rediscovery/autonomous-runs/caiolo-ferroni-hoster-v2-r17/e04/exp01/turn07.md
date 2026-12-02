```python
from math import comb
from time import monotonic

# Test the remaining regime: high rank with q below the large-field bound.
# A permutation with isolated descents and no final descent contributes
# q^(binom(n,2)-inv) t^des to G_n. Prepending its first symbol i adds
# n-i coinversions. In a descent the old permutation must start with an ascent.
def projective(Q, R):
    f = [[Q], [0]]
    ascent = [[Q], [0]]
    G = [[1], [1], [Q]]
    binary_power = Q & (Q-1) == 0
    powers = [Q**i for i in range(R)]
    logq = Q.bit_length()-1
    for n in range(3,R+1):
        d = (n-1)//2
        old = len(G[-1])
        suffix = G[-1]+[0]*(d+1-old)
        desc = [0]*(d+1)
        nf, na = [], []
        total = [0]*(d+1)
        for i in range(n):
            mult = powers[n-1-i]
            shift = (n-1-i)*logq
            if binary_power:
                av = [v << shift for v in suffix]
                fv = [(v+w) << shift for v,w in zip(suffix,desc)]
            else:
                av = [v*mult for v in suffix]
                fv = [(v+w)*mult for v,w in zip(suffix,desc)]
            na.append(av)
            nf.append(fv)
            total = [a+b for a,b in zip(total,fv)]
            if i<n-1:
                for j in range(old):
                    suffix[j] -= f[i][j]
                for j in range(min(old,d)):
                    desc[j+1] += ascent[i][j]
                if old>d:
                    assert not ascent[i][d]
        assert total[0]==Q**comb(n,2)
        f,ascent = nf,na
        G.append(total)
    return G

GRID_BITS = 36
N = 1 << GRID_BITS
def sign_oracle(g,Q):
    # s in [0,1] parametrizes t=-q*s/(1-s). Test signs of the integer
    # polynomial (1-s)^d Gamma(t), including its limit at s=1.
    d = len(g)-1
    scaled = [c*Q**i for i,c in enumerate(g)]
    p = [(-1)**j*sum(scaled[i]*comb(d-i,j-i) for i in range(j+1))
         for j in range(d+1)]
    shift = max(0,max(abs(c).bit_length() for c in p)-(384+4*d))
    trunc = [c >> shift for c in p][::-1]
    err = 2*(d+1)
    def sign(k):
        if k==0:
            return (g[0]>0)-(g[0]<0)
        if k==N:
            return (-1)**d*((g[-1]>0)-(g[-1]<0))
        v = trunc[0]
        for c in trunc[1:]:
            v = c+((v*k) >> GRID_BITS)
        # Each rounding is downward, and k/N lies in [0,1].
        if v>0:
            return 1
        if v < -err:
            return -1
        v = p[-1]
        for i in range(d-1,-1,-1):
            v = v*k+(p[i] << (GRID_BITS*(d-i)))
        return (v>0)-(v<0)
    return sign

def vertex(G,n,Q,m,l):
    h = G[n][:]
    for i,c in enumerate(G[n-1]):
        h[i] -= m*c
    for i,c in enumerate(G[n-2]):
        h[i+1] -= l*c
    return h

def alternating(sgn,seps):
    return all(sgn(s)==(-1)**i for i,s in enumerate(seps))

def roots_on_grid(sgn,seps):
    rr = []
    for i,(a,b) in enumerate(zip(seps,seps[1:])):
        before = (-1)**i
        while b-a>1:
            k = (a+b)//2
            sign = sgn(k)
            if sign==before:
                a=k
            elif sign==0:
                a=b=k
            else:
                b=k
        rr.append((a+b)//2)
    return rr

total = 0
unsupported = []
t0 = monotonic()
for Q,R in ((2,128),(3,128),(5,112),(16,128),(64,112),(127,96),
            (256,96),(1024,96),(65536,80)):
    G = projective(Q,R)
    if Q==2:
        assert G[6]==[32768,189376,124776]
    prev = []
    certified = 0
    for n in range(3,R+1):
        d = (n-1)//2
        seps = [0]+prev[:d-1]+[N]
        sgn = sign_oracle(G[n],Q)
        if not alternating(sgn,seps):
            print("full PG separator unresolved at q,rank",Q,n,flush=True)
            break
        if n>=24:
            D=(Q-1)**(n-2)
            verts=(((Q-1)*D,0),(Q*D,D))
            failed=[(m,l) for m,l in verts if not alternating(
                sign_oracle(vertex(G,n,Q,m,l),Q),seps)]
            if failed:
                unsupported.append((Q,n,failed))
            else:
                certified+=1
        prev=roots_on_grid(sgn,seps)
    total+=certified
    print("q",Q,"rank 24 through",R,"whole triangles certified",certified,
          "elapsed seconds",int(monotonic()-t0),flush=True)
print("Total new triangles",total,"unresolved vertices",unsupported[:3])
```
