```python
from math import comb, factorial, gcd
from fractions import Fraction
from collections import Counter
from time import monotonic
from hashlib import sha256

start = monotonic()
M = 73
R = []
for h in range(3):
    r = [[0]*(M+1) for _ in range(M+1)]
    r[0][0] = 1
    for s in range(1,M+1):
        for k in range(s+1):
            r[s][k] = (k+h)*r[s-1][k] + (r[s-1][k-1] if k else 0)
    R.append(r)

def counts(h,s,k,m):
    total = R[h][s][k]
    bad = R[h][s-2][k-1] if m and k else 0
    survives = R[h][s-2][k-2] if m and k>=2 else 0
    return total-bad-survives, survives

rows = {}
for h in (1,2):
    for s in range(M+1):
        for m in range(1+int(s>=2)):
            full, used, bare = [], [], []
            for k in range(s+1):
                for b,(f,n) in enumerate(zip(counts(h,s,k,m),counts(0,s,k,m))):
                    idx = 2*k+b
                    if f: full.append((idx,f))
                    if f>n: used.append((idx,f-n))
                    if n and k<s: bare.append((idx,n))
            rows[h,2*s+m] = full,used,bare

leaf = {(h,l): [(j,comb(l,j)*h**(l-j)) for j in range(l)]
        for h in (1,2) for l in range(M+1)}
def dot(row,values):
    return sum(c*values[i] for i,c in row)

# Independent reconstruction without packed coefficients or palindromic reflection.
# Write v_n=(-1)^n g_n. Each proper quotient of size k>1 contributes
# -Phi_{n-k} v_k, and the source term is Phi_{n-2}.
# At z=-j(j+1), Phi_d=(a^(d+1)-b^(d+1))/(a-b), a=j+1, b=-j.
def sample(j):
    a,b = j+1,-j
    pw = [[p**i for i in range(M+3)] for p in (a,b)]
    phi = [(u-v)//(a-b) for u,v in zip(pw[0][1:],pw[1][1:])]
    size = 2*M+2
    V = [[[[0]*size for _ in range(M+1)] for _ in range(3)] for _ in range(2)]
    out = {}
    for l in range(M+1):
        T = [[[0]*size for _ in range(2)] for _ in range(2)]
        for s in range(M-l+1):
            n = 1+s+l
            for m in range(1+int(s>=2)):
                idx = 2*s+m
                sums = []
                for i,p in enumerate((a,b)):
                    scale = pw[i][M-s-l]
                    u,z = [],[]
                    for h in (1,2):
                        v = V[i][h-1]
                        t = T[i][h-1]
                        t[idx] = sum(c*v[k][idx] for k,c in leaf[h,l])
                        full,used,bare = rows[h,idx]
                        u.append((dot(full,t)+dot(used,v[l]))//scale)
                        z.append(dot(bare,v[l])//scale)
                        if h==2:
                            z.append(dot(bare,V[i][2][l])//scale)
                    sums.append((u,z))
                (u,z),(w,y) = sums
                one = (phi[n-2]-(a*(u[0]+z[0])-b*(w[0]+y[0]))//(a-b)
                       if n>1 else 0)
                val = [one]
                for e in (1,0):
                    k = 2-e
                    left = u[1]+z[k]+a*(u[0]+e*(z[0]+one))
                    right = w[1]+y[k]+b*(w[0]+e*(y[0]+one))
                    v = phi[n-1]-(a*left-b*right)//(a-b)
                    val.append(v if e or n>1 else 0)
                    if m and s+l==M:
                        out[s,e] = (-1)**(n+1)*v
                for i in (0,1):
                    for k,v in enumerate(val):
                        V[i][k][l][idx] = v*pw[i][M-s-l]
                if (s,l,m)==(2,0,1):
                    assert val[2] == 3-5*j*(j+1)  # C4 = U_{3,4}
                if (s,l,m)==(3,0,0):
                    assert one == 6-6*j*(j+1)     # K4
    return out

js = range(1,38)
nodes = [-j*(j+1) for j in js]
samples = []
for j in js:
    samples.append(sample(j))
    if j in (1,12,24,37):
        print("independent exact samples",j,"elapsed",round(monotonic()-start,1),flush=True)

def interpolate(vals):
    v = vals[:]
    for k in range(1,len(v)):
        for i in range(len(v)-1,k-1,-1):
            v[i],rem = divmod(v[i]-v[i-1], nodes[i]-nodes[i-k])
            assert rem==0
    c = [v[-1]]
    for i in reversed(range(len(v)-1)):
        c = [v[i]-nodes[i]*c[0]]+[x-nodes[i]*y for x,y in zip(c,c[1:])]+[c[-1]]
    return c

G = {key: interpolate([q[key] for q in samples]) for key in samples[0]}
for (s,e),g in G.items():
    expected = ((factorial(s+1)-factorial(s)) << (73-s))-(1-e)*(factorial(s)-factorial(s-1))
    assert len(g)==37 and min(g)>0 and g[0]==expected
payload = '\n'.join(f'{s},{e}:'+','.join(map(str,G[s,e])) for s,e in sorted(G))
print("SHA256 of ascending gamma rows (s,e:coeffs; LF-separated; no final LF)",
      sha256(payload.encode('ascii')).hexdigest(),flush=True)

def sign(x): return (x>0)-(x<0)
def var(v):
    v = [x for x in v if x]
    return sum(a!=b for a,b in zip(v,v[1:]))
def sturm(g):
    def primitive(p):
        d = abs(gcd(*p))
        return [v//d for v in p] if d else []
    a = primitive(list(reversed(g)))
    b = primitive([v*(len(a)-1-i) for i,v in enumerate(a[:-1])])
    vi,vz = [],[]
    while True:
        vi.append(sign(a[0])*(-1)**(len(a)-1))
        vz.append(sign(a[-1]))
        if not b: break
        r = a
        while len(r)>=len(b):
            c,d = abs(b[0]),sign(b[0])*r[0]
            rr = [c*v-d*w for v,w in zip(r,b)]+[c*v for v in r[len(b):]]
            i = 0
            while i<len(rr) and rr[i]==0: i+=1
            r = rr[i:]
        a,b = b,primitive([-v for v in r])
    return len(g)-len(a),var(vi),var(vz)

print("actual-graph Sturm (sqfree degree,V(-inf),V(0)):",
      Counter(sturm(g) for g in G.values()),"elapsed",round(monotonic()-start,1),flush=True)
for numer,denom in [(7,10**70),(75,10**71),(8,10**70),(12,10**70),
                    (15,10**70),(2,10**69),(22,10**70)]:
    w = Fraction(numer,denom)
    g = [w.denominator*x+w.numerator*y for x,y in zip(G[2,0],G[73,0])]
    print("diagnostic lambda =",numer,"/",denom,"Sturm",sturm(g),flush=True)

def at(g,t):
    v = g[-1]
    shift = t.denominator.bit_length()-1
    for i,c in enumerate(reversed(g[:-1]),1):
        v = (c<<(i*shift))-t.numerator*v
    return sign(v)

grid = sorted({Fraction(j,8)*Fraction(2)**e for e in range(-90,16) for j in range(8,16)}
              |{Fraction(4947,1048576)})
roots = {}
for key,g in G.items():
    out = []
    left,sl = Fraction(0),1
    for right in grid:
        sr = at(g,right)
        if not sr: out.append([right,right])
        elif sl and sr!=sl: out.append([left,right])
        left,sl = right,sr
    assert len(out)==36
    roots[key] = out

def refine(key,i):
    l,r = roots[key][i]
    if l==r: return
    m = (l+r)/2
    sm = at(G[key],m)
    if not sm: roots[key][i] = [m,m]
    elif sm==(-1)**i: roots[key][i][0] = m
    else: roots[key][i][1] = m

def compare(k,i,q,j):
    for _ in range(200):
        l,r = roots[k][i]
        u,v = roots[q][j]
        if r<u: return -1
        if v<l: return 1
        if l==r==u==v: return 0
        refine(k,i)
        refine(q,j)
    raise ArithmeticError(("unresolved root comparison",k,i,q,j))

for label,pairs in [
    ("increase s, no terminal edge",[((s,0),(s+1,0)) for s in range(2,73)]),
    ("increase s, terminal edge",[((s,1),(s+1,1)) for s in range(2,73)]),
    ("insert terminal edge",[((s,0),(s,1)) for s in range(2,74)])]:
    trends = Counter()
    for k,q in pairs:
        right = sum(compare(k,i,q,i)==-1 for i in range(36))
        strict = ((right==36 and all(compare(q,i,k,i+1)==-1 for i in range(35)))
                  or (right==0 and all(compare(k,i,q,i+1)==-1 for i in range(35))
                      and all(compare(k,i,q,i)==1 for i in range(36))))
        trends[right,strict] += 1
    print(label,"(number of t_j shifting right, strict interlacing):",trends,flush=True)
print("elapsed",round(monotonic()-start,1))
```
