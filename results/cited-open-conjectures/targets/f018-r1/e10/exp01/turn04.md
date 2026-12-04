```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction
import sympy as sp

S = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
FACS = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
O = (0,)*6
I = [tuple(int(i==j) for j in range(6)) for i in range(6)]
B = sp.zeros(6)
for i,j in ((0,1),(1,2),(2,0),(2,3),(3,4),(4,2),(4,5)):
    B[i,j],B[j,i] = 1,-1
Bi = B.inv()
assert tuple(B*sp.Matrix((-1,0,0,1,0,1)))==I[1]

@cache
def pt(i,j):
    if i>j:
        return pt(j,i)
    if j==i+1 or (i,j)==(0,8):
        return {O:1}
    if (i,j) in S:
        return {I[S.index((i,j))]:1}
    a,b = next((a,b) for a,b in S if i<a<j<b or a<i<b<j)
    d = I[S.index((a,b))]
    ans = Counter()
    for c,e in ((a,b),(b,a)):
        for p,m in pt(i,c).items():
            for q,n in pt(j,e).items():
                ans[tuple(x+y-z for x,y,z in zip(p,q,d))] += m*n
    return dict(ans)

H,bases = [],[]
for f in FACS:
    raw = {tuple(map(int,Bi*sp.Matrix(k))):v for k,v in pt(*f).items()}
    low = tuple(map(min,zip(*raw)))
    H.append({tuple(a-b for a,b in zip(k,low)):v for k,v in raw.items()})
    bases.append(tuple(map(int,B*sp.Matrix(low))))

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def direct(m):
    # All coefficients on the union of two sets of slabs. Deficits grow
    # monotonically, so terms discarded in this Laurent product cannot return.
    bits = (sum(m)+1).bit_length()
    mask = 2**bits-1
    def pack(h):
        return sum(a<<(bits*j) for j,a in enumerate(h))
    p = {0:1}
    for terms,n in zip(H,m):
        caps = tuple(map(max,zip(*terms)))
        shifts = [(pack((x,caps[1]-y,caps[2]-z,u,caps[4]-v,w)),c)
                  for (x,y,z,u,v,w),c in terms.items()]
        for _ in range(n):
            new = defaultdict(int)
            for s,c in shifts:
                for h,b in p.items():
                    k = h+s
                    if ((k>>(2*bits))&mask)<=2 or (((k>>bits)&mask)+((k>>(4*bits))&mask)<=1):
                        new[k] += b*c
            p = new
    A,b,c,D,E,F = m
    Y,Z,V = A+b+E,b+D+E+F,c+D+E+F
    slabs = defaultdict(dict)
    for k,n in p.items():
        x,dy,r,u,dv,w = ((k>>(bits*i))&mask for i in range(6))
        slabs[Y-dy,Z-r,V-dv][x,u,w] = n
    return slabs

def splits(caps,n):
    if not caps:
        if n==0:
            yield ()
        return
    for i in range(max(0,n-sum(caps[1:])),min(n,caps[0])+1):
        for p in splits(caps[1:],n-i):
            yield (i,)+p

# Kernel notation: an interval [a,b] stands for C(b-a,t-a).
# A certificate of synchronization is that all lower endpoints have spread
# <=1 and all upper endpoints have spread <=1, separately in each coordinate.
def synchronized(ker):
    return all(max(col)-min(col)<=1 for col in zip(*ker)) if ker else True

def zdef(m,y,z,v):
    A,b,c,D,E,F = m
    T = Counter()
    r = b+D+E+F-z
    for rb,rd,re,rf in splits((b,D,E,F),r):
        base = prod(C(m,k) for m,k in zip((b,D,E,F),(rb,rd,re,rf)))
        for d,e0,eta in product(range(rb+re+1),range(rd+re+1),range(rf+1)):
            a = y-b-E+d
            g = v-D-E-F+e0+eta
            c0 = base*C(rb+re,d)*C(rd+re,e0)*C(rf,eta)*C(A,a)*C(c,g)
            if c0:
                k = (a,A+D+F-rd-rf,g,c+b-rb,0,v-F+eta)
                assert all(k[j]<=k[j+1] for j in (0,2,4))
                T[k] += c0
    return T

def yvdef(m,y,z,v,xu):
    A,b,c,D,E,F = m
    T = Counter()
    for ay,by,ey in splits((A,b,E),A+b+E-y):
        for cv,dv,ev,fv in splits((c,D,E,F),c+D+E+F-v):
            for o in range(max(0,ey+ev-E),min(ey,ev)+1):
                base = (C(A,ay)*C(b,by)*C(E,ey)*C(c,cv)*C(D,dv)*C(F,fv)
                        *C(ey,o)*C(E-ey,ev-o))
                X,U = D+F-dv-fv,b-by
                eligible = X+U+E-ey-ev+o
                for ax,cu in product(range(ay+1),range(cv+1)):
                    x0,u0 = A-ay+ax,c-cv+cu
                    marked = xu-x0-u0
                    if not 0<=marked<=min(z,X+U):
                        continue
                    weight = base*C(ay,ax)*C(cv,cu)*C(eligible-marked,z-marked)
                    if weight:
                        T[x0,x0+X,u0,u0+U,0,v-F+fv] += weight
    return T

@cache
def binrow(lo,hi):
    return [(i,C(hi-lo,i-lo)) for i in range(lo,hi+1)]

def expand(ker,out,xu=None):
    for (a,b,c,d,e,f),weight in ker.items():
        for x,xx in binrow(a,b):
            for u,uu in binrow(c,d):
                if xu is not None and x+u!=xu:
                    continue
                pre = weight*xx*uu
                for w,ww in binrow(e,f):
                    out[x,u,w] += pre*ww

def kval(k,x,u,w):
    a,b,c,d,e,f = k
    return C(b-a,x-a)*C(d-c,u-c)*C(f-e,w-e)

obstruction = None
def check(m):
    global obstruction
    A,b,c,D,E,F = m
    Y,Z,V = A+b+E,b+D+E+F,c+D+E+F
    slabs = direct(m)
    base = sp.Matrix([sum(n*p[j] for n,p in zip(m,bases)) for j in range(6)])
    count = [0]*3
    best = [None]*3
    coeffs = [0,0]
    for y,z,v in product(range(Y+1),range(Z+1),range(V+1)):
        r = Z-z
        thin = Y-y+V-v<=1
        if r>2 and not thin:
            continue
        target = slabs.get((y,z,v),{})
        ker = {}
        if r<=2:
            ker = zdef(m,y,z,v)
            out = Counter()
            expand(ker,out)
            assert out==target,(m,y,z,v,"z")
            assert r>1 or synchronized(ker)
            coeffs[0] += len(out)
        if thin:
            out = Counter()
            for xu in range(A+D+F+c+b+1):
                T = yvdef(m,y,z,v,xu)
                assert synchronized(T)
                expand(T,out,xu)
            assert out==target,(m,y,z,v,"yv")
            coeffs[1] += len(out)

        for (xl,ul,wl),L in target.items():
            R = target.get((xl-2,ul+2,wl+2),0)
            if not R:
                continue
            x,u,w = xl-1,ul+1,wl+1
            M = target.get((x,u,w),0)
            num,den = M*M,L*R
            assert num>=den,("Ptolemy failure",m,(x,y,z,u,v,w),(L,M,R))
            cats = ([0] if r<=1 else [1] if r==2 else [])+([2] if thin else [])
            for j in cats:
                count[j] += 1
                old = best[j]
                if old is None or num*old[1]<old[0]*den:
                    h = (x,y,z,u,v,w)
                    lc = tuple(map(int,base+B*sp.Matrix(h)))
                    best[j] = (num,den,h,lc,(L,M,R))
            if r==2 and obstruction is None and len(ker)>1:
                parts = [(k,tuple(kval(k,x-q,u+q,w+q) for q in (-1,0,1)))
                         for k in ker]
                for i,(k,(a1,b1,c1)) in enumerate(parts):
                    for t,(a2,b2,c2) in parts[i+1:]:
                        cross = 2*b1*b2-a1*c2-a2*c1
                        if cross<0:
                            h = (x,y,z,u,v,w)
                            lc = tuple(map(int,base+B*sp.Matrix(h)))
                            obstruction = (m,h,lc,(L,M,R),k,(a1,b1,c1),t,(a2,b2,c2),cross)
                            break
                    if obstruction is not None:
                        break
    print(m,"Ptolemy coefficients matched [r<=2,dy+dv<=1]",coeffs,
          "triples [r<=1,r=2,dy+dv<=1]",count,flush=True)
    for q in best:
        if q:
            print("  minimum",Fraction(q[0],q[1]),"h, Laurent center, triple",*q[2:],flush=True)

for m in ((2,2,3,4,1,2),(1,3,2,2,5,2),(4,3,4,5,3,4),
          (2,5,3,2,9,3),(3,2,5,8,2,3),(0,2,3,4,1,0),(2,3,0,1,4,2)):
    check(m)
print("r=2 pairwise obstruction (NOT a row failure):",obstruction,flush=True)
```
