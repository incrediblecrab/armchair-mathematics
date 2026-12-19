```python
from itertools import permutations, product
from math import isqrt, prod
import numpy as np
import sympy as sp

P = list(permutations(range(4)))
idx = {p:i for i,p in enumerate(P)}
pm = [[sum(1 << p[j] for j in range(4) if w >> j & 1)
       for w in range(16)] for p in P]
T = np.empty((384,384), dtype=np.int16)
for i,p in enumerate(P):
    for j,q in enumerate(P):
        T[16*i:16*i+16,16*j:16*j+16] = (
            16*idx[tuple(p[k] for k in q)] + np.bitwise_xor.outer(range(16),pm[i]))
inv = (T==0).argmax(axis=1)
J = T[T,inv[:,None]].tolist()
mul = T.tolist()
bit = [1<<i for i in range(384)]
def mask(xs):
    return sum(bit[x] for x in xs)
def signed(g):
    return tuple((i+1)*(-1 if (g%16>>i)&1 else 1) for i in P[g//16])
def act(g,x):
    out = [0]*4
    for j,k in enumerate(P[g//16]):
        out[k] = x[j]*(-1 if (g%16>>k)&1 else 1)
    return tuple(out)

codes = {(0,15)}
for w in range(1,15):
    codes |= {tuple(sorted(set(c)|{a^w for a in c})) for c in codes}
codes = sorted(codes,key=lambda c:(len(c),c))
pc = [{c:tuple(sorted(row[w] for w in c)) for c in codes} for row in pm]
cyc = []
den = []
for g in range(384):
    p,s = P[g//16],g%16
    seen = set()
    cy = []
    d = [1,-1]
    for j in range(4):
        if j in seen:
            continue
        b = 0
        while j not in seen:
            b |= 1<<j
            seen.add(j)
            j = p[j]
        k = b.bit_count()
        eps = (-1)**((b&s).bit_count())
        cy.append((b,eps))
        d = [a-eps*v for a,v in zip(d+[0]*k,[0]*k+d)]
    cyc.append(cy)
    den.append(d)

f2,pol,fixed = {},{},{}
for c in codes:
    for g in range(384):
        if pc[g//16][c]!=c:
            continue
        cy = cyc[g]
        terms = [(sum(e==1 and not (b&w) for b,e in cy),
                  sum(e==1 and bool(b&w) for b,e in cy))
                 for w in c if all((w&b) in (0,b) and not(e==-1 and w&b)
                                    for b,e in cy)]
        L = [sum((2*(m//2)+1)**i*(2*((m+1)//2))**j for i,j in terms)
             for m in range(15)]
        a = [sum(den[g][k]*L[m-k] for k in range(min(m,5)+1)) for m in range(15)]
        fixed[c,g] = (L[1],L[2])
        f2[c,g] = a[2]
        pol[c,g] = not any(a[5:])
def badinv(c,g):
    return g!=0 and mul[g][g]==0 and (
        not pol[c,g] or abs(f2[c,g])>f2[c,0])

groups = {1:((0,),())}
ambient = (0,)
chain = [(1<<i,2) for i in range(4)] + [
    (16*idx[p],n) for p,n in [((1,0,3,2),2),((2,3,0,1),2),
                               ((1,2,0,3),3),((1,0,2,3),2)]]
for a,n in chain:
    cos = tuple(mul[a][k] for k in ambient)
    add = {}
    for K,(els,gs) in groups.items():
        skip = set()
        for x in cos:
            if x in skip:
                continue
            xx = mul[x][x]
            xp = xx if n==2 else mul[xx][x]
            if not K&bit[xp] or any(not K&bit[J[x][g]] for g in gs):
                continue
            lift = tuple(mul[x][k] for k in els)
            skip.update(lift)
            ys = els+lift+(tuple(mul[xx][k] for k in els) if n==3 else ())
            add[mask(ys)] = (ys,gs+(x,))
    groups.update(add)
    ambient += cos+(tuple(mul[a][x] for x in cos) if n==3 else ())
assert len(groups)==1659

# Only code covers that repair all involution restrictions need new tables.
p0 = 12289
grid = np.arange(p0,dtype=np.int64)
rng = np.random.default_rng(20261203)
def mi(x):
    return pow(int(x)%p0,-1,p0)
def inverse(A):
    r = len(A)
    B = np.column_stack((A,np.eye(r,dtype=np.int64)))
    for i in range(r):
        js = np.flatnonzero(B[i:,i])
        if not len(js):
            return None
        j = i+int(js[0])
        B[[i,j]] = B[[j,i]]
        row = B[i]*mi(B[i,i])%p0
        B = (B-B[:,i,None]*row)%p0
        B[i] = row
    return B[:,r:]
def table(hs):
    hv = np.array(sorted(hs),dtype=int)
    reps,sz = [],[]
    label = np.full(384,-1,dtype=int)
    for x in hv:
        if label[x]>=0:
            continue
        cl = {J[h][x] for h in hs}
        label[list(cl)] = len(reps)
        reps.append(int(x))
        sz.append(len(cl))
    r,n = len(sz),len(hs)
    ii = label[inv[reps]]
    isc = np.array([mi(a) for a in sz],dtype=np.int64)
    where = label[T[np.ix_(reps,inv[hv])]]
    indicator = np.eye(r,dtype=np.int64)[label[hv]]
    while True:
        A = rng.integers(p0,size=r,dtype=np.int64)[where]@indicator%p0
        B = np.empty((r,r),dtype=np.int64)
        v = np.eye(r,dtype=np.int64)[0]
        for j in range(r):
            B[:,j] = v
            v = A@v%p0
        R = inverse(B)
        if R is not None:
            break
    z = np.ones(p0,dtype=np.int64)
    for t in (R@v%p0)[::-1]:
        z = (z*grid-t)%p0
    roots = np.flatnonzero(z==0)
    assert len(roots)==r
    V = np.ones((r,r),dtype=np.int64)
    for j in range(1,r):
        V[:,j] = V[:,j-1]*roots%p0
    S = V@R%p0
    norm = ((S*S[:,ii]%p0)@isc)%p0
    d2 = [n*mi(a)%p0 for a in norm]
    ds = np.array([isqrt(v) for v in d2])
    assert np.array_equal(ds**2,d2) and sum(d2)==n
    return reps,sz,label,S[:,ii]*ds[:,None]*mi(n)%p0,S*ds[:,None]%p0*isc%p0

root = next(r for j in range(2,p0) if
            pow(r:=pow(j,(p0-1)//24,p0),12,p0)!=1 and pow(r,8,p0)!=1)
z = sp.Symbol("z")
def exact_chi(g,lab,row):
    h = 0
    powers = []
    while True:
        powers.append(int(row[lab[h]]))
        h = mul[h][g]
        if h==0:
            break
    n = len(powers)
    assert 24%n==0
    spec = [mi(n)*sum(v*pow(root,(-24//n*k*j)%24,p0)
                      for j,v in enumerate(powers))%p0 for k in range(n)]
    assert sum(spec)==int(row[0])
    return sp.rem(sum(v*z**(24//n*k) for k,v in enumerate(spec)),z**8-z**4+1,z)

X = list(product((-1,0,1),repeat=4))
def parity(x):
    return sum((a%2)<<j for j,a in enumerate(x))
def obstruction(c,hs):
    failures = []
    for q in X:
        if sum(a!=0 for a in q)>2:
            continue
        stab = tuple(h for h in hs if act(h,q)==q)
        pts = [x for x in X if all(not a or a==b for a,b in zip(q,x))
               and all(act(h,x)==x for h in stab)]
        if any(parity(x) in c for x in pts):
            continue
        failures.append((len(stab),q,stab,pts))
    if not failures:
        return None
    n,q,stab,pts = min(failures)
    return q,n,[signed(h) for h in groups[mask(stab)][1]],pts

seen = set()
found = 0
for H,(hs,gens) in groups.items():
    if H in seen:
        continue
    N = [a for a in range(384) if all(H&bit[J[a][g]] for g in gens)]
    skip = set()
    for a in range(384):
        if a not in skip:
            seen.add(mask(J[a][h] for h in hs))
            skip.update(mul[a][n] for n in N)
    ops = sorted({a//16 for a in N})
    stable = [c for c in codes if all(pc[g//16][c]==c for g in gens)]
    ok = {c:not any(badinv(c,g) for g in hs) for c in stable}
    covers = [(c,e) for c in stable for e in stable
              if not ok[c] and ok[e] and len(e)==2*len(c) and set(c)<=set(e)
              and (c,e)==min((pc[a][c],pc[a][e]) for a in ops)]
    if not covers:
        continue
    reps,sz,lab,M,ct = table(hs)
    def mult(c):
        return (M@np.array([f2[c,g] for g in reps])+p0//2)%p0-p0//2
    for c,e in covers:
        u,v = mult(c),mult(e)
        for i in np.flatnonzero((u<0)&(v<0)):
            found += 1
            ch = [exact_chi(g,lab,ct[i]) for g in reps]
            print("SURVIVOR: order, signed generators:",len(hs),[signed(g) for g in gens])
            print("class reps:",[signed(g) for g in reps])
            print("sizes:",sz,"ordinary character (z=primitive 24th root):",ch)
            for name,b in [("before",c),("after",e)]:
                vals = [f2[b,g] for g in reps]
                exact = sp.rem(sum(k*f*sp.sympify(y).subs(z,z**23) for k,f,y in zip(sz,vals,ch)),
                               z**8-z**4+1,z)/len(hs)
                print(name,"code",b,"chi_P and chi_2P", [fixed[b,g] for g in reps])
                print("phi2",vals,"multiplicity",exact,"polynomial",all(pol[b,h] for h in hs))
                assert exact==(u[i] if name=="before" else v[i])
                print("bad involution class reps (g, phi2(g), polynomial):",
                      [(signed(g),f2[b,g],pol[b,g]) for g in reps if badinv(b,g)])
                print("failed face, stabilizer order and gens, ALL fixed ambient points:",
                      obstruction(b,hs))
assert found==1

# Smallest polynomial hidden negative: ordinary S3 x C2 table independently.
tr = 16*idx[(1,0,2,3)]
cy = 16*idx[(1,2,0,3)]
reps = [b+s for s in (0,7) for b in (0,tr,cy)]
hs = tuple(16*i+s for i,p in enumerate(P) if p[3]==3 for s in (0,7))
print("Order-12 case: class order 1, (12), (123), then each times diag(-1,-1,-1,1).")
for c in codes:
    if not all(pc[h//16][c]==c for h in hs):
        continue
    vals = [f2[c,g] for g in reps]
    mults = []
    for eps in (1,-1):
        for row in ((1,1,1),(1,-1,1),(2,0,-1)):
            a = sum(n*t*(u+eps*v) for n,t,u,v in zip((1,3,2),row,vals,vals[3:]))
            assert a%12==0
            mults.append(a//12)
    print(c,"phi2",vals,"multiplicities",mults,"obstruction",obstruction(c,hs))
```
