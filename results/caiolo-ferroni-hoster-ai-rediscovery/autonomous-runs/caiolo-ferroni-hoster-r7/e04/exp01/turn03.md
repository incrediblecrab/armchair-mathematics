```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic

R = 55
W = R*(2*R.bit_length()+6)
MASK = (1<<W)-1
HALF = 1<<(W-1)
C = [[comb(i,j) for j in range(i+1)] for i in range(R+1)]
fac = [factorial(i) for i in range(R+1)]

@cache
def S(n,k):
    if k<0 or k>n:
        return 0
    return int(k==0) if n==0 else k*S(n-1,k)+S(n-1,k-1)

@cache
def assign(n,k,m):
    return sum((-1)**z*C[k-m][z]*(k-z)**n for z in range(k-m+1))

@cache
def trans(x,y,l,k):
    # x,y newly participating vertices and l old mixed blocks -> k mixed blocks.
    return sum(S(l,m)*assign(x,k,m)*assign(y,k,m)//fac[k-m]
               for m in range(max(int(l>0),k-min(x,y)),min(k,l)+1))

# Exact Kronecker encoding of the gamma variable at 2^W.
# A shifted coefficient is a mixed difference of order <=2r-2.
# Each grid gamma coefficient counts a subset of maximal chains and is
# <=(4r^2)^r by edge labelling, so balanced W-bit decoding is unique.
def unpack(x,s):
    v = []
    for _ in range(s+1):
        a = x & MASK
        if a>=HALF:
            a -= MASK+1
        v.append(a)
        x = (x-a)>>W
    assert x==0
    return tuple(v)

A = [[[0]*(min(p,q)+1) for q in range(R)] for p in range(R)]
def empty():
    return [[0]*R for _ in range(R)]
old,older = empty(),empty()
old[0][0] = 1

def next_layer(n):
    global old,older
    new = empty()
    for p in range(n+1):
        for q in range(p,n+1):
            k = p+q-n
            val = 0
            if 1<=k<=p:
                accu = [0]*n
                accu[0] = trans(p,q,0,k)
                for c in range(1,p+1):
                    x = p-c
                    for d in range(1,q+1):
                        y = q-d
                        lo = max(1,c+d-n+1,k-min(x,y))
                        hi = min(c,d)
                        if lo>hi:
                            continue
                        scale = C[p][c]*C[q][d]
                        arr = A[c][d]
                        xx,yy = (x,y) if x<=y else (y,x)
                        for l in range(lo,hi+1):
                            m = trans(xx,yy,l,k)
                            if m:
                                accu[c+d-l] += (m*scale)*arr[l]
                # g_j=sum_i (-1)^i binom(j-i,i)t^i;
                # g_0=g_1=1, g_j=g_{j-1}-t*g_{j-2}.
                f,g = 0,0
                for c0 in accu:
                    f,g = c0+f-(g<<W),f
                val = (g<<W)-f
                A[p][q][k] = A[q][p][k] = val
            new[p][q] = new[q][p] = val+old[p][q]-(older[p][q]<<W)
    old,older = new,old

def ev(P,a,b):
    v,bp = P[-1],1
    for c in reversed(P[:-1]):
        bp *= b
        v = -a*v + bp*c
    return v

def at_anchor(B,r,h,i,j):
    l = r+1-h
    return sum(C[h][u]*sum(C[l][v]*B[i+u][j+v]
               for v in range(min(l,r-1-j)+1))
               for u in range(min(h,r-1-i)+1))

def bad_anchor(E,r,sg):
    # Start at (1,r). Walk the antidiagonal using Pascal translation.
    q = [[sum(C[r][v]*row[j+v] for v in range(r-j))
          for j in range(r)] for row in E]
    for i in range(r-1):
        q[i] = [x+y for x,y in zip(q[i],q[i+1])]
    for h in range(1,(r+1)//2+1):
        for i,row in enumerate(q):
            for j,x in enumerate(row):
                if sg*x<=0:
                    return h,i,j
        if h==(r+1)//2:
            break
        for row in q:
            for j in range(r-2,-1,-1):
                row[j] -= row[j+1]
        for i in range(r-1):
            q[i] = [x+y for x,y in zip(q[i],q[i+1])]
    return None

def certify(r):
    n,s = r-1,(r-1)//2
    B = [[(-1)**n*x for x in row[:r]] for row in old[:r]]
    P = [[unpack(x,s) for x in row] for row in B]
    for z in (0,-1):
        witness = bad_anchor([[v[z] for v in row] for row in P],r,1)
        if witness:
            return ("endpoint failed",z,witness)
    def lookup(w):
        return unpack(at_anchor(B,r,*w),s)
    samples = list(dict.fromkeys(lookup(w) for w in
        [(1,0,0),((r+1)//2,0,0),(1,n,n),(1,0,n),((r+1)//2,n,0)]))
    if r==5:
        assert lookup((3,0,0))==(31,357,175)
    if r==13:
        assert lookup((7,0,0))[:3]==(116914351,125985730013,8230501015299)
    passed = {}
    for mesh in (1,4,12,32,96):
        grid = sorted({Fraction((mesh+j)*(1<<max(e,0)),mesh*(1<<max(-e,0)))
                       for e in range(-2*r,2*r.bit_length()+1) for j in range(mesh)})
        while True:
            runs = [[1,[]]]
            for v in grid:
                a,b = v.numerator,v.denominator
                z = ev(samples[0],a,b)
                sg = (z>0)-(z<0)
                if sg and all(sg*ev(f,a,b)>0 for f in samples[1:]):
                    if sg!=runs[-1][0]:
                        runs.append([sg,[]])
                    runs[-1][1].append(v)
            if runs[-1][0]!=(-1)**s:
                runs.append([(-1)**s,[]])
            if len(runs)!=s+1:
                break
            cuts = [vs[len(vs)//2] for sg,vs in runs[1:-1]]
            for i,v in enumerate(cuts,1):
                sg = (-1)**i
                if passed.get(v)==sg:
                    continue
                E = [[ev(f,v.numerator,v.denominator) for f in row] for row in P]
                bad = bad_anchor(E,r,sg)
                if bad:
                    witness = lookup(bad)
                    assert sg*ev(witness,v.numerator,v.denominator)<=0
                    samples.append(witness)
                    break
                passed[v] = sg
            else:
                return ("certified",mesh,tuple(map(str,cuts)),len(samples))
    return ("no common cuts on mesh",len(samples))

start = monotonic()
for n in range(1,R):
    next_layer(n)
    r = n+1
    if r in (5,13,25) or r>=26:
        result = certify(r)
        print(r,result,"seconds",round(monotonic()-start,1),flush=True)
        if result[0]!="certified":
            break
    if monotonic()-start>210:
        break
```
