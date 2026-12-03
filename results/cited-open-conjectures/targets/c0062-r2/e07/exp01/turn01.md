```python
import tempfile, pathlib, sys, time
from importlib.util import find_spec

work = pathlib.Path(tempfile.mkdtemp(prefix="rectmac-"))
print("workspace", work, "accelerators",
      {p: bool(find_spec(p)) for p in ("gmpy2", "flint")}, flush=True)

src = r'''
from functools import cache
from itertools import permutations, product
from collections import Counter, defaultdict
from math import factorial, prod

def parts(n, r, hi=None):
    if r == 1:
        if hi is None or n <= hi:
            yield (n,)
        return
    for a in range((n+r-1)//r, min(n, n if hi is None else hi)+1):
        for v in parts(n-a, r-1, a):
            yield (a,)+v

def orbit(v):
    return factorial(len(v)) // prod(factorial(a) for a in Counter(v).values())

def unpack(z, bits):
    # Recover signed coefficients strictly between -2^(bits-1) and 2^(bits-1).
    if not z:
        return [0]
    sign = 1 if z > 0 else -1
    z = abs(z)
    w = bits//8
    raw = z.to_bytes(((z.bit_length()+bits-1)//bits)*w, "little")
    B = 1 << bits
    out, carry = [], 0
    for i in range(0,len(raw),w):
        x = int.from_bytes(raw[i:i+w], "little")+carry
        carry = int(x >= B//2)
        out.append(sign*(x-carry*B))
    if carry:
        out.append(sign)
    while len(out)>1 and not out[-1]:
        out.pop()
    return out

@cache
def kernel(r,k):
    # Encode the first r-1 Laurent exponents in radix 64. All coordinates
    # stay in [-18,18], and total exponent zero determines the last one.
    b = 8*((r*(r-1)*k+2+7)//8)
    steps = [64**j for j in range(r-1)]+[0]
    D = {0:1}
    for a in range(k):
        for i in range(r):
            for j in range(r):
                if i == j:
                    continue
                step = steps[i]-steps[j]
                E = D.copy()
                for v,c in D.items():
                    E[v+step] = E.get(v+step,0)-(c << (a*b))
                D = E
    # v is a decreasing deviation from the mean in the Whittaker content.
    # Extraction uses the coefficient of x^(-v) in Delta.
    L = (r-1)*k
    out = {}
    for u in parts(r*L,r,2*L):
        v = tuple(i-L for i in u)
        c = D.get(-sum(i*j for i,j in zip(v,steps)),0)
        if c:
            out[v] = tuple(unpack(c,b))
    return out

def independent_moments(r,m,k):
    # In r variables solve F(D m_eta)=E_rect F(m_eta) in Schur
    # coordinates for F=[P_rect(t,t^k)], with F(s_rect)=1.
    from sympy.polys.rings import ring
    from sympy.polys.domains import ZZ
    R,z = ring("z",ZZ)
    def pol(c):
        return R.from_dict({(i,):a for i,a in enumerate(c) if a})
    ker = kernel(r,k)
    den = pol(ker[(0,)*r])
    rect = (m,)*r
    delta = tuple(range(r-1,-1,-1))
    alt = [(p,(-1)**sum(p[i]<p[j] for i in range(r) for j in range(i+1,r)))
           for p in permutations(delta)]
    P = [z**j for j in range(r*m+k*(r-1)+1)]
    er = sum((P[m+k*a] for a in delta),R.zero)
    sch = {}
    checked = 0
    for eta in sorted(parts(r*m,r)):
        # Multiply m_eta and D m_eta by the Vandermonde; read off
        # strictly decreasing exponents to get their Schur coordinates.
        A = Counter()
        V = defaultdict(Counter)
        for g in set(permutations(eta)):
            for p,sg in alt:
                u = tuple(x+y for x,y in zip(g,p))
                if any(x<=y for x,y in zip(u,u[1:])):
                    continue
                nu = tuple(x-y for x,y in zip(u,delta))
                A[nu] += sg
                for a,d in zip(g,p):
                    V[nu][a+k*d] += sg
        assert A[eta]==1
        H = {nu:R.from_dict({(i,):a for i,a in v.items() if a})-er*A[nu]
             for nu,v in V.items()}
        if eta == rect:
            sch[eta] = den
        else:
            total = sum((h*sch[nu] for nu,h in H.items() if nu!=eta and h),R.zero)
            sch[eta] = (-total).exquo(H[eta])
        moment = sum((a*sch[nu] for nu,a in A.items() if a),R.zero)
        deviation = tuple(a-m for a in eta)
        assert moment == orbit(eta)*pol(ker.get(deviation,())), (r,m,k,eta)
        checked += 1
    return checked
'''
(work/"rect.py").write_text(src)
sys.path.insert(0,str(work))
from rect import kernel, independent_moments
start=time.monotonic()
for r in (3,4):
    for k in (2,3,4,6):
        K=kernel(r,k)
        count=sum(independent_moments(r,m,k) for m in range(1,14//r+1))
        print("r,k",r,k,"kernel orbits",len(K),"verified elementary-basis moments",
              count,"elapsed",round(time.monotonic()-start,1),flush=True)
```
