```python
from math import comb, gcd
from functools import lru_cache

r, k, i = 601, 12, 1
N = r+k
A = [comb(r-1-j, j) for j in range((r-1)//2+1)]
B = [r*comb(r-j, j)//(r-j) for j in range(r//2+1)]
F = {}
for j,a in enumerate(A):
    for h in range(max(0,r-1-j-r//2), min(r//2,r-1-j)+1):
        l = r-1-j-h
        c, rem = divmod(a*B[h]*B[l], r)
        assert not rem
        F[r-1-2*j,r-2*h,r-2*l] = c
for _ in range(k):
    G = {}
    for (x,y,z),c in F.items():
        for v,w in (((x-1,y+1,z+1),x), ((x+1,y-1,z+1),y),
                    ((x+1,y+1,z-1),z)):
            if w: G[v] = G.get(v,0)+w*c
    F = G
P = [[0]*(N//2-j+1) for j in range(3)]
for (x,y,z),c in F.items():
    if x//2 < 3: P[x//2][y//2] += c
assert all(p == p[::-1] and p[0]>0 for p in P)
p = P[i]
d = len(p)-1
C = [0]*len(P[i-1])
for j,c in enumerate(P[i-1]):
    h,z = 2*j+N%2, 2*(len(C)-1-j)+N%2
    if h>=2: C[j-1] += comb(h,2)*c
    C[j] += (h*z+h+z)*c
    if z>=2: C[j+1] += comb(z,2)*c

def prim(f):
    while f and not f[-1]: f.pop()
    if not f: return []
    g = gcd(*f)
    return [v//g for v in f]

def negrem(f,g):
    f,g = prim(f[:]),prim(g[:])
    while len(f)>=len(g):
        a,b = f[-1],g[-1]
        h = gcd(a,b)
        u,v = abs(b)//h, (a//h)*(1 if b>0 else -1)
        shift = len(f)-len(g)
        f = [x*u for x in f]
        for j,c in enumerate(g): f[shift+j] -= v*c
        f = prim(f)
    return [-x for x in f]

R = negrem(C,p)
J = prim(P[i+1][:])
assert len(R)==len(J)==d
a = [p[0]]
for x in p[1:-1]: a.append(x-a[-1])
assert d%2==1 and a[-1]==p[-1]
K = 192
D = 1<<K

class Sign:
    def __init__(self,coef):
        self.coef = [c<<64 for c in coef]
    def __call__(self,m):
        a = self.coef
        w = a[-1]
        for c in reversed(a[:-1]): w = c-((m*w)>>K)
        if abs(w)<=len(a):
            w = a[-1]
            for j,c in enumerate(reversed(a[:-1]),1):
                w = (c<<(K*j))-m*w
        return (w>0)-(w<0)
    def interval(self,l,u):
        # Rigorous outward-rounded bounds for the whole interval [-u/D,-l/D].
        lo = hi = self.coef[-1]
        for c in reversed(self.coef[:-1]):
            v = (l*lo,l*hi,u*lo,u*hi)
            lo,hi = c+((-max(v))>>K),c-(min(v)>>K)
        return 1 if lo>0 else -1 if hi<0 else 0

anchor = lru_cache(None)(Sign(prim(a)))
tests = [Sign(J),Sign(R),Sign(R[::-1])]
assert J==J[::-1]
@lru_cache(None)
def marks(x): return tuple(f(x) for f in tests)
def reduce_bracket(l,u,target):
    while marks(l)!=(target,)*3 or marks(u)!=(target,)*3:
        if u-l<=1:
            return l,u,tuple(f.interval(l,u) for f in tests)
        m = (l+u)//2
        s = anchor(m)
        if s==0: l=u=m
        elif s==target: l=m
        else: u=m
    return l,u,None

# Recover the endpoint signs at the one bracket the 60-bit mesh did not resolve.
l,u = (572051476<<(K-60)), (572051477<<(K-60))
assert (anchor(l),anchor(u))==(1,-1)
l,u,issue = reduce_bracket(l,u,1)
g = gcd(l,u,D)
print("exceptional bracket for -rho:",l//g,u//g,"denominator",D//g,
      "anchor signs",(anchor(l),anchor(u)),"adj,-rem,reversed -rem signs",
      (marks(l),marks(u)),"issue",issue,flush=True)

M = 2*d+8
while True:
    brackets = []
    last = None
    for j in range(M+1):
        x = D*j**4//M**4
        s = anchor(x)
        if not s:
            brackets.append((x,x)); last=None
        else:
            if last is not None and last[1]!=s: brackets.append((last[0],x))
            last=(x,s)
    if len(brackets)==d//2: break
    M*=2
    assert M<=64*d
issues=[]
for j,(l,u) in enumerate(brackets):
    s=(-1)**j
    if l!=u: assert (anchor(l),anchor(u))==(s,-s)
    l,u,issue=reduce_bracket(l,u,s)
    if issue is not None: issues.append((j,l,u,issue,s))
center=(-1)**(d//2)
print("degree",d,"isolated reciprocal pairs",len(brackets),"center signs",
      (anchor(D),marks(D)),"expected",center,"issues",issues,flush=True)
if not issues and anchor(D)==center and marks(D)==(center,)*3:
    print("All",d,"adjacent residues strictly positive and all",d,
          "lower-contribution residues strictly negative. No common roots.")
```
