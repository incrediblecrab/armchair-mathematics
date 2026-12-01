```python
from math import comb, factorial, gcd, log10, floor
from fractions import Fraction
from collections import Counter
from time import monotonic
import sympy as sp

start = monotonic()
M = 73
fac = [factorial(i) for i in range(M+3)]
C = [[comb(i,j) for j in range(i+1)] for i in range(M+2)]

# R[h][s][k]: k nonempty unlabelled blocks, plus h labelled boxes
# (terminal blocks), each of which can receive zero or more vertices.
R = []
for h in range(3):
    r = [[0]*(M+1) for _ in range(M+1)]
    r[0][0] = 1
    for s in range(1,M+1):
        for k in range(s+1):
            r[s][k] = (k+h)*r[s-1][k] + (r[s-1][k-1] if k else 0)
    R.append(r)

def dense(h,s,k,m):
    total = R[h][s][k]
    if not m:
        return (total,0)
    bad = R[h][s-2][k-1] if k >= 1 else 0
    survives = R[h][s-2][k-2] if k >= 2 else 0
    return (total-bad-survives, survives)

rows = {}
for s in range(M+1):
    for m in range(1+(s>=2)):
        for h in (1,2):
            allh, absorbed, bare = [], [], []
            for k in range(s+1):
                for b,(v,v0) in enumerate(zip(dense(h,s,k,m),dense(0,s,k,m))):
                    if v: allh.append((v,k,b))
                    if v-v0: absorbed.append((v-v0,k,b))
                    if v0 and k<s: bare.append((v0,k,b))
            rows[h,s,m] = allh,absorbed,bare

# Pack integer coefficient vectors. At each quotient rank the sum of
# flag counts above the flats is at most the full maximal-flag count.
N = M+2
width = 96
bits = width*8
bias = 1 << (bits-1)
assert N*(1<<N)*fac[N]*fac[N-1]//(1<<(N-1)) < bias
biasword = bias.to_bytes(width,'little')
biasvec = [int.from_bytes(biasword*n,'little') for n in range(N+1)]

def build(n,u):
    # V_n=(-1)^n H_n. The one-block partition was handled separately.
    # (1-x)V_n=1-x^(n-1)-U+x^(n-1)U(1/x),
    # where U is the sum of V over proper nontrivial quotients.
    raw = (biasvec[n]+u).to_bytes(width*n,'little')
    p = n-2
    acc = 1
    half = []
    for i in range(p//2+1):
        j = n-1-i
        acc += (int.from_bytes(raw[j*width:(j+1)*width],'little') -
                int.from_bytes(raw[i*width:(i+1)*width],'little'))
        half.append((-1)**n*acc)
    a = half + (half[::-1] if p%2 else half[-2::-1])
    v = int.from_bytes(b''.join(c.to_bytes(width,'little') for c in a),'little')
    return (-1)**n*v, a

def gamma(a):
    p = len(a)-1
    g = []
    for i in range(p//2+1):
        g.append(a[i]-sum(c*comb(p-2*j,i-j) for j,c in enumerate(g)))
    assert all(c>0 for c in g)
    return g

V, G = {}, {}
for l in range(M+1):
    T = {}
    for s in range(M-l+1):
        for m in range(1+(s>=2)):
            ab, no = {}, {}
            for h in (1,2):
                T[h,s,m] = sum((C[l][j]*h**(l-j))*V[h,1,s,j,m] for j in range(l))
                allh,absorbed,bare = rows[h,s,m]
                ab[h] = (sum(w*T[h,k,b] for w,k,b in allh) +
                         sum(w*V[h,1,k,l,b] for w,k,b in absorbed))
                for e in ((1,) if h==1 else (0,1)):
                    no[h,e] = sum(w*V[h,e,k,l,b] for w,k,b in bare)
            n = s+l+1
            single_mu = fac[s]-(fac[s-1] if m else 0)
            edge_mu = (fac[s+1]-(fac[s] if m else 0)) << l
            if n==1:
                v1 = 0  # one-block terms are already in build's source term
            else:
                v1,a = build(n,ab[1]+no[1,1])
                assert a[0]==single_mu
                if (s,l,m)==(3,0,0): assert a==[6,18,6]
            V[1,1,s,l,m] = v1
            for e in (0,1):
                if not e and n==1:
                    V[2,e,s,l,m] = 0  # disconnected, never a valid quotient
                    continue
                u = ab[2]+no[2,e]+ab[1]+(no[1,1]+v1 if e else 0)
                v,a = build(n+1,u)
                assert a[0]==edge_mu-(0 if e else single_mu)
                V[2,e,s,l,m] = v
                if s+l==M and m:
                    G[s,e] = gamma(a)
del V
print("exact polynomials:",len(G),"elapsed",round(monotonic()-start,2),flush=True)

def sgn(v): return (v>0)-(v<0)
def variations(signs):
    v = [i for i in signs if i]
    return sum(a!=b for a,b in zip(v,v[1:]))

def sturm(g):
    def prim(a):
        if not a: return []
        d = gcd(*a)
        return [v//abs(d) for v in a]
    a = prim(g[::-1])
    b = prim([v*(len(a)-1-i) for i,v in enumerate(a[:-1])])
    seq = [a]
    while b:
        seq.append(b)
        r = a[:]
        while len(r)>=len(b):
            c, d = abs(b[0]), sgn(b[0])*r[0]
            rr = [c*v-d*w for v,w in zip(r,b)] + [c*v for v in r[len(b):]]
            j = 0
            while j<len(rr) and rr[j]==0: j+=1
            r = rr[j:]
        a,b = b,prim([-v for v in r])
    vi = variations([sgn(p[0])*(-1)**(len(p)-1) for p in seq])
    vz = variations([sgn(p[-1]) for p in seq])
    return len(g)-len(seq[-1]),vi,vz

cut = Fraction(4947,1048576)
grid = sorted({Fraction(j,8)*Fraction(2)**e for e in range(-90,16) for j in range(8,16)}|{cut})
def sign_at(g,t):
    v = g[-1]
    k = t.denominator.bit_length()-1
    for i,c in enumerate(reversed(g[:-1]),1):
        v = -t.numerator*v+(c<<(k*i))
    return sgn(v)

stats, transitions = Counter(), {0:[],1:[]}
for s in range(2,M+1):
    for e in (0,1):
        g = G[s,e]
        signs = [1]+[sign_at(g,t) for t in grid]+[(-1)**(len(g)-1)]
        nr = variations(signs)
        below = variations(signs[:grid.index(cut)+2])
        stats[(len(g)-1,nr)] += 1
        if not transitions[e] or transitions[e][-1][1]!=below:
            transitions[e].append((s,below))
        if nr!=len(g)-1:
            st = sturm(g)
            print("grid shortfall",s,e,nr,"Sturm",st,flush=True)
            if st[1]-st[2]<st[0]:
                print("CANDIDATE",s,e,g,flush=True)
        if s in (8,24,40,56,68,72):
            print("s,edge,degree,bracketed,below_cut:",s,e,len(g)-1,nr,below,flush=True)
print("sweep",stats,"below-cut transitions",transitions,"elapsed",round(monotonic()-start,2),flush=True)

t = sp.Symbol('t')
def poly(g):
    return sp.Poly.from_list([(-1)**i*g[i] for i in reversed(range(len(g)))],t,domain=sp.ZZ)
A,B = poly(G[2,0]),poly(G[73,0])
D = A.gcd(B)
A,B = A.exquo(D), B.exquo(D)
W = (A.diff()*B-A*B.diff()).primitive()[1]
ivals = W.intervals(inf=0,eps=sp.Rational(1,10**40))
print("endpoint gcd degree",D.degree(),"Wronskian degree",W.degree(),"nonnegative critical abscissae",len(ivals),flush=True)

# Outward interval evaluation, with a common dyadic denominator per degree.
def bounds(P,lo,hi):
    c = [int(v) for v in P.all_coeffs()]
    a = b = c[0]
    for i,v in enumerate(c[1:],1):
        a,b = (a*(lo if a>=0 else hi)+(v<<(200*i)),
               b*(hi if b>=0 else lo)+(v<<(200*i)))
    return a,b

regions = []
assert A.degree()==B.degree()
for (l,r),mult in ivals:
    lo,hi = int(sp.floor(l*(1<<200))),int(sp.ceiling(r*(1<<200)))
    a,b = bounds(A,lo,hi)
    c,d = bounds(B,lo,hi)
    if c*d<=0:
        print("unresolved critical denominator near",float(l),flush=True)
        continue
    corners = [Fraction(-u,v) for u in (a,b) for v in (c,d)]
    low,high = min(corners),max(corners)
    if low>0:
        regions.append((low,high))
        print("positive critical weight near",format(float((low+high)/2),'.9e'),"at t",format(float(l),'.10g'),flush=True)
regions.sort()
for (_,low),(high,_) in zip(regions,regions[1:]):
    if low>=high: continue
    mid = (low+high)/2
    scale = Fraction(10)**floor(log10(float(mid)))
    while True:
        w = round(mid/scale)*scale
        if low<w<high: break
        scale /= 10
    mixed = [w.denominator*a+w.numerator*b for a,b in zip(G[2,0],G[73,0])]
    st = sturm(mixed)
    print("A+weight*B:",w,"squarefree degree,V(-inf),V(0)",st,flush=True)
    if st[1]-st[2]<st[0]:
        print("certified bad endpoint mixture; not a matroid",flush=True)
        break
print("elapsed",round(monotonic()-start,2))
```
