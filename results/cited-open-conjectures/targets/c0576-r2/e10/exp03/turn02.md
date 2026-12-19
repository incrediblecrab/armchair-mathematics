```python
# Independent check of every endpoint, using only Chow straightening and
# the LLPP formula in the notes; no blowup or Euler-polynomial recurrence.
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Fr
from itertools import permutations, combinations
from math import factorial, prod, ceil
import numpy as np

E, T = 1023, 764
cols = [8+x for x in range(8)] + [1,2]
def bits(S):
    return [i for i in range(10) if S >> i & 1]
def lin(S, images):
    a = 0
    for i,x in enumerate(images):
        if S >> i & 1:
            a ^= x
    return a
rn = []
for S in range(E+1):
    A = {0}
    for i in bits(S):
        A |= {a ^ cols[i] for a in A}
    rn.append(len(A).bit_length()-1)
rk = [S.bit_count()+rn[E^S]-4 for S in range(E+1)]
def cl(S):
    return sum(1<<i for i in range(10) if rk[S | 1<<i] == rk[S])
L = cl(5)
fl = [F for F in range(E+1) if cl(F)==F]
up = {F:[G for G in fl if F!=G and F&G==F] for F in fl}
@cache
def mid(P,B):
    return tuple(G for G in up[P] if G!=B and B&G==G)
basis = [cols[i] for i in [0,1,2,4]]
coord = {lin(S,basis):S for S in range(16)}
group = []
for a in permutations(cols,4):
    perm = [lin(coord[x],a) for x in cols]
    if set(perm)==set(cols):
        p = [cols.index(x) for x in perm]
        if sum(1<<p[i] for i in bits(T))==T:
            group.append(p)
orb = {F:min(sum(1<<p[i] for i in bits(F)) for p in group)
       for F in fl if rk[F] in (3,4,5)}
reps = sorted(set(orb.values()))

# Top degree of x_{C[0]} ... x_{C[4]} for a weak flag.
# At a repeated F, use the relation for i in F\P and j in B\F.
@cache
def degree(C):
    for k in range(4):
        if C[k]==C[k+1]:
            F = C[k]
            P = next((G for G in reversed(C[:k]) if G!=F),0)
            B = next((G for G in C[k+2:] if G!=F),E)
            i = (F^P) & -(F^P)
            j = (B^F) & -(B^F)
            D = C[:k]+C[k+1:]
            return -sum(degree(tuple(sorted(D+(G,))))
                        for G in (*[H for H in mid(P,F) if H&i],
                                  *[H for H in mid(F,B) if not H&j]))
    return 1

# Build one integer stencil W: for any homogeneous degree-five f,
# 120 deg(f) = sum_J W[J] f(1_J). Repeated entries of J add.
# This is coefficient extraction by fifth finite differences.
W = defaultdict(int)
def visit(C,P):
    if len(C)<5:
        if P:
            visit(C+(P,),P)
        for G in up[P]:
            if G!=E:
                visit(C+(G,),G)
        return
    n = degree(C)
    if n:
        n *= 120//prod(factorial(k) for k in Counter(C).values())
        for s in range(1,6):
            w = n*(-1)**(5-s)
            for J in combinations(C,s):
                W[J] += w
visit((),0)
items = [(J,w) for J,w in W.items() if w]
print("Chow stencil:",degree.cache_info().currsize,"weak flags;",
      len(items),"nonzero evaluation points", flush=True)
degree.cache_clear()
del W
x = np.zeros((len(items),5),dtype=np.int64)
f = np.zeros_like(x)
w = np.array([v for _,v in items],dtype=object)
for a,(J,_) in enumerate(items):
    for G in J:
        col = rk[G]-1
        x[a,col] += 1
        f[a,col] = G
del items
alpha = (x*(f&1)).sum(axis=1)
ul = alpha-(x*((f&L)==L)).sum(axis=1)
tail = np.cumsum(x[:,::-1],axis=1)[:,::-1]
h = alpha[:,None]-tail
ht = np.array([max(0,(S&T).bit_count()-1) for S in range(E+1)])
betaH = ht[f]
pa = np.stack([alpha**k for k in range(1,6)])
pu = np.stack([ul**k for k in range(1,6)])
delta = np.stack([h**k-(h+x)**k for k in range(1,6)])
pb = 6*pa+(delta*betaH).sum(axis=2)
indices = {}
orbarray = np.array([orb.get(S,-1) for S in range(E+1)])
for R in reps:
    indices[R] = np.flatnonzero(orbarray[f[:,rk[R]-1]]==R)
def evals(p):
    # p_k = sum_F n_F h_F^k - alpha^k.  Signed LLPP integrand is e_5.
    a,b,c,d,e = p
    assert np.max(np.abs(p),axis=1).tolist()[0] <= 170
    vol = (a+alpha)**5
    e120 = a**5-10*a**3*b+15*a*b**2+20*a*a*c-20*b*c-30*a*d+24*e
    return vol,e120
def exactdiv(x,k):
    q,r = divmod(int(x),k)
    assert r==0
    return q
def total(y,den,idx=None):
    if idx is None:
        return exactdiv(w @ y.astype(object),den)
    return exactdiv(w[idx] @ y[idx].astype(object),den)

assert total(alpha**5,120)==1 and total(ul**2*alpha**3,120)==0
vals = defaultdict(list)
for m in range(1,5):
    for s in range(3):
        for t in (0,1):
            p = m*pb+(s-1)*pa+t*pu
            v,q = evals(p)
            baseV,baseQ = total(v,120),total(q,14400)
            for r in (3,4,5):
                for sg in (-1,1):
                    vs,qs = evals(p-sg*delta[:,:,r-1])
                    dv,dq = vs-v,qs-q
                    for R in reps:
                        if rk[R]==r:
                            idx = indices[R]
                            vals[R,m,s,sg].append((baseV+total(dv,120,idx),
                                                   baseQ+total(dq,14400,idx)))
print("independent LLPP/Chow evaluations:",2*len(vals),flush=True)

# For each corank-two interval the intermediate parts partition B\P;
# this records the exact affine packing inequality and a witness if false.
cuts = []
for P in fl:
    for B in up[P]:
        if rk[B]-rk[P]==2:
            A = mid(P,B)
            def slack(z):
                return z(B)+(len(A)-1)*z(P)-sum(z(G) for G in A)
            u = slack(lambda F:int(F&L==L))
            assert u in (0,1)
            cuts.append((P,B,A,u,slack(lambda F:int(ht[F])),int(B==E),
                         Counter(orb[G] for G in A if G in orb)))
def intersect(I,b,k):
    if I is None: return None
    lo,hi = I
    if k>0: lo=max(lo,Fr(-b,k))
    elif k<0: hi=min(hi,Fr(-b,k)) if hi is not None else Fr(-b,k)
    elif b<0: return None
    return None if hi is not None and hi<lo else (lo,hi)

status = Counter()
boundary = []
example = None
integer_numerical = 0
for key,((v,q),(v1,q1)) in sorted(vals.items()):
    R,m,s,sg = key
    dv,dq = v1-v,q1-q
    I = intersect(intersect((Fr(0),None),v-1,dv),-1-q,-dq)
    if I is None:
        status["numerically empty"]+=1
        continue
    integer_numerical += I[1] is None or ceil(I[0])<=I[1]
    J = I
    for P,B,A,u,hb,se,cnt in cuts:
        b = m*hb+s*se-sg*((orb.get(B)==R)+(len(A)-1)*(orb.get(P)==R)-cnt[R])
        if b<0 and u==0:
            status["permanently not nef"]+=1
            if example is None and (I[1] is None or ceil(I[0])<=I[1]):
                example = (key,(v,dv),(q,dq),tuple(map(str,I)),P,B,A,b,u)
            break
        J = intersect(J,b,u)
    else:
        if J is None:
            status["nef too late"]+=1
        elif J[1] is not None and ceil(J[0])>J[1]:
            status["no integer"]+=1
            boundary.append((key,(v,dv),(q,dq),tuple(map(str,J))))
        else:
            status["OPEN"]+=1
print("independent classification:",dict(status),
      "numerically feasible before nef tests at an integer:",integer_numerical)
print("example: seed,(V0,dV),(Q0,dQ),window,P,B,intermediate masks,slack0,slope:",
      example)
print("remaining rational windows:",boundary)
```
