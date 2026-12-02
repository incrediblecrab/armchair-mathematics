```python
from math import prod, factorial
from functools import cache
from collections import Counter
import hashlib

# Seek a shorter certificate for the SAME family: two explicit sign changes
# of R(z)=g0*z^3-q*g1*z^2+q^2*g2*z-q^3*g3.
stable = [S for S in range(32) if not (S & (S << 1))]
W = [[sum((-1)**(6-k-T.bit_count()) for S in stable
          if S.bit_count()==k and not (S & T))
      for k in range(4)] for T in range(64)]

@cache
def weights(q):
    p = tuple(q**i for i in range(8))
    C = q**15 * prod(x-1 for x in p[1:7])
    w = {}
    for T in range(1,64):
        r = [i+1 for i in range(6) if T & (1<<i)]
        den = prod(p[b]-p[j] for a,b in zip([0]+r,r) for j in range(a,b))
        a,rem = divmod(C,den)
        assert not rem
        v = w.setdefault((r[0],r[-1]),[0]*4)
        for k in range(4):
            v[k] += a*W[T][k]
    return p,C,w

def scaled(q,U,V):
    p,C,w = weights(q)
    Y,A,L = p[7]*(1+U),p[6]*(1+U),1+V
    g = [C*L**6*a for a in W[0]]
    py = pz = 1
    for m in range(1,7):
        py *= Y-p[m-1]
        pz *= A-L*p[m-1]
        v = L**6*py-L**(6-m)*pz
        for t in range(m,7):
            for k,a in enumerate(w[m,t]):
                g[k] += a*v
            v *= Y-p[t]
    return g

# Independent incidence-algebra check. Compress zeta by orbits of the
# stabilizer of the deleted subspace; columns count lower flats by type.
@cache
def B(q,n,k):
    if not 0 <= k <= n:
        return 0
    return prod(q**n-q**i for i in range(k))//prod(q**k-q**i for i in range(k))

def incidence_check(q,n,s):
    types = [(0,0)] + [(t,h) for t in range(1,7)
                       for h in range(max(0,t+s-n),min(t-1,s)+1)] + [(n,s)]
    ranks = [t for t,h in types[:-1]]+[7]
    N = len(types)
    Z = [[0]*N for _ in types]
    for i,(k,j) in enumerate(types):
        for l,(t,h) in enumerate(types):
            if j <= h and 0 <= k-j <= t-h:
                Z[i][l] = B(q,h,j)*B(q,t-h,k-j)*q**((h-j)*(k-j))
    M = [[0]*N for _ in types]
    for i in reversed(range(N)):
        M[i][i] = 1
        for l in range(i+1,N):
            M[i][l] = -sum(Z[i][k]*M[k][l] for k in range(i+1,l+1))
    L = q**(n-s-1)
    g = scaled(q,q**(n-7)-1,L-1)
    C = weights(q)[1]*L**6
    assert all(a%C==0 for a in g)
    g = [a//C for a in g]
    for x in (-3,-2,-1,0,2,3,4):
        H = [0]*(N-1)+[1]
        for i in reversed(range(N-1)):
            for l in range(i+1,N):
                rev = sum(M[i][k]*x**(ranks[k]-ranks[i])*Z[k][l]
                          for k in range(i,l+1))
                K,r = divmod((-1)**(ranks[l]-ranks[i])*rev,x-1)
                assert not r
                H[i] += K*H[l]
        assert H[0] == sum(a*x**k*(1+x)**(6-2*k) for k,a in enumerate(g))
    return len(types)
for args in ((2,7,0),(2,7,6),(2,9,3),(3,8,2),(4,7,0),(7,10,9)):
    print("definition vs flag formula, all 7 evaluations agree:",args,
          "orbit count",incidence_check(*args),flush=True)

facts = [factorial(i) for i in range(66)]
def monomials(vals):
    v = list(vals)
    ds = []
    while v:
        a,r = divmod(v[0],facts[len(ds)])
        assert not r
        ds.append(a)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [ds.pop()]
    for j in reversed(range(len(ds))):
        p = [ds[j]-j*p[0]]+[a-j*b for a,b in zip(p,p[1:])]+[p[-1]]
    return p

def slice_at(q):
    vals = [[scaled(q,u,v) for u in range(7)] for v in range(7)]
    data = {}
    for k in range(4):
        urows = [monomials(g[k] for g in row) for row in vals]
        for u,col in enumerate(zip(*urows)):
            for v,a in enumerate(monomials(col)):
                data.setdefault((u,v),[]).append(a)
    return data

qs = list(range(2,67))
tables = [slice_at(q) for q in qs]
def sign_certificate(sign,fun):
    scales = []
    for q in qs:
        h,l = fun(q)
        scales.append([sign*(-q*l)**k*h**(3-k) for k in range(4)])
    stats = Counter()
    digest = hashlib.sha256()
    constant = None
    for v in range(7):
        for u in range(7):
            seq = [sum(a*b for a,b in zip(tab[u,v],mult))
                   for tab,mult in zip(tables,scales)]
            if seq[0]<0 or seq[-1]<0:
                return None
            cs = monomials(seq)
            assert cs.pop()==0 # degree <= 57+3+3 = 63
            if min(cs)<0:
                return None
            if u==v==0:
                constant = cs[0]
            stats.update((a>0)-(a<0) for a in cs)
            for a in cs:
                digest.update((str(a)+"\n").encode())
    if constant>0:
        return dict(stats),constant,digest.hexdigest()

for h,l in ((1,1),(3,4),(1,2),(2,3),(5,4)):
    cert = sign_certificate(1,lambda q:(h,l))
    if cert:
        print("positive R at z=h/l; h,l =",h,l,"certificate",cert,flush=True)
        break
else:
    print("no constant lower separator certified")
for d in (1,2,3):
    ok = False
    for b in (4,3,2,5,6,7,8,1,9,10,12,16,20):
        cert = sign_certificate(-1,lambda q:(2*d*(q-1)+b,d*(q-1)))
        if cert:
            print("negative R at z=2+b/(d*(q-1)); b,d =",b,d,
                  "certificate",cert,flush=True)
            ok = True
            break
    if ok:
        break
else:
    print("no upper separator in trial list; discriminant certificate still applies")
```
