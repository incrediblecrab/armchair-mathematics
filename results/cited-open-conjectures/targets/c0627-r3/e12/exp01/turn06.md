```python
from itertools import product
from collections import Counter
import numpy as np

# Work entirely over F_3. The complete three-block enumerator is the
# identity coefficient of a product of indexed group-ring linear factors.
# In each factor put U=x0+x1+x2, V=x1+2*x2, W=x2. It becomes
# U+V*(X^g-1)+W*(X^g-1)^2. The augmentation ideal has power 2r+1
# zero, so the complete enumerator has V,W weighted degree at most 2r.
def fibres(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]

def block(n, cyclic, budget):
    shapes=fibres(n); ix={p:i for i,p in enumerate(shapes)}
    def monomial(a,b,c):
        f={(0,0):1}
        for e,lin in [(a,(1,1,1)),(b,(0,1,2)),(c,(0,0,1))]:
            for _ in range(e):
                t=Counter()
                for (i,j),v in f.items():
                    for (di,dj),w in zip(((0,0),(1,0),(0,1)),lin):
                        if w: t[i+di,j+dj]+=v*w
                f={k:v%3 for k,v in t.items() if v%3}
        return np.array([f.get((i,j),0) for _,i,j in shapes],np.int16)
    rot=[ix[(b,c,a)] for a,b,c in shapes]
    neg=[ix[(a,c,b)] for a,b,c in shapes]
    cols=[(b+2*c,monomial(a,b,c)) for a,b,c in
          sorted(shapes,key=lambda t:t[1]+2*t[2]) if b+2*c<=budget]
    basis=[]
    for sign in (1,2):
        piv={}
        for w,f0 in cols:
            f=f0.copy()
            z=(np.r_[f[rot]-f,f[neg]-sign*f] if cyclic else f[neg]-sign*f)%3
            while np.any(z):
                j=int(np.flatnonzero(z)[0])
                if j not in piv:
                    c=int(z[j])
                    piv[j]=(z*c%3,f*c%3)
                    break
                Z,F=piv[j]; c=int(z[j])
                z=(z-c*Z)%3; f=(f-c*F)%3
            else:
                assert np.any(f)
                basis.append((w,sign,f))
    return ix,basis

def mark_counts():
    # The affine dependencies have coordinate sum zero. At affine rank
    # seven they are <1>; at affine rank six they are <1,u>.
    ans={}
    for tag in ("free","117","144","225","333"):
        if tag=="free":
            words=[(a,)*9 for a in range(3)]
        else:
            u=np.repeat(np.arange(3),list(map(int,tag)))
            words=[tuple((a+b*u)%3) for a,b in product(range(3),repeat=2)]
        ans[tag]=Counter(tuple(w.count(i) for i in range(3)) for w in words)
    return ans

def test(r,tail_zero):
    n=2*r+3
    I,P=block(9,True,2*r)
    J,T=block(n,tail_zero,2*r)
    cols=np.array([(i,j,k) for i,(a,s,_) in enumerate(P)
                   for j,(b,t,_) in enumerate(P)
                   for k,(c,u,_) in enumerate(T)
                   if a+b+c<=2*r and s*t*u%3==1]).T
    i,j,k=cols
    p=np.stack([f for _,_,f in P]).T
    t=np.stack([f for _,_,f in T]).T
    e=(9,0,0); o=(n,0,0)
    rows=[(e,e,o)]
    rows.extend(((9-a,a,0),(9-b,b,0),(n-h,h,0))
                for K in (3,21) for a in range(10) for b in range(10)
                for h in [K-a-b] if 0<=h<=n)
    basic=len(rows)
    single=[s for s in fibres(9) if (s[1]-s[2])%3==0 and s!=e]
    rows.extend((s,e,o) for s in single)
    rows.extend((e,s,o) for s in single)
    A=np.stack([p[I[a],i]*p[I[b],j]*t[J[c],k]%3 for a,b,c in rows])
    # Exact left-kernel relations, retaining multipliers in the original
    # row order so an obstruction is reproducible without an LP solver.
    def relations(A):
        m=A.shape[0]; piv={}; ker=[]
        for h,row in enumerate(A):
            z=row.copy(); u=np.zeros(m,np.int16); u[h]=1
            while np.any(z):
                h0=int(np.flatnonzero(z)[0]); v=int(z[h0])
                if h0 not in piv:
                    piv[h0]=(z*v%3,u*v%3); break
                Z,U=piv[h0]; z=(z-v*Z)%3; u=(u-v*U)%3
            else: ker.append(u)
        return np.array(ker,np.int16).reshape((-1,m))
    def check(A,b):
        W=relations(A)
        return next((w for w in W if int(w@b)%3),None)
    base=np.zeros(basic,np.int16); base[0]=1
    w=check(A[:basic],base)
    print("r",r,"tail centered",tail_zero,"filtered invariant columns",len(i),
          "forbidden/normalization rows",basic,"unconditioned obstruction",
          None if w is None else [(h,int(w[h])) for h in np.flatnonzero(w)],flush=True)
    if w is not None: return
    W=relations(A)
    counts=mark_counts()
    tags=[s for s in counts if r==7 or s!="free"]
    rejected=[]; live=[]
    for h,ta in enumerate(tags):
        for tb in tags[h:]:
            b=np.r_[base,[counts[ta][s]%3 for s in single],
                         [counts[tb][s]%3 for s in single]].astype(np.int16)
            fail=np.flatnonzero((W@b)%3)
            if len(fail):
                w=W[fail[0]]
                rejected.append((ta,tb))
                if len(rejected)==1:
                    mult=[(int(u),int(w[u])) for u in np.flatnonzero(w)]
                    print("first exact obstruction",ta,tb,"multipliers",mult,
                          "rhs mod 3",int(w@b)%3,flush=True)
                    assert not np.any((w@A)%3)
            else: live.append((ta,tb))
    print("conditioned rows",len(rows),"left nullity",len(W),
          "inconsistent mod 3",rejected,"consistent mod 3",live,flush=True)

# At L=35 translation can make the 17-tail sum zero without changing
# either marked sum or any length-3 or length-21 sum. At L=33 also
# test the zero-tail-sum subcase, but do not assume it in general.
for r,tail_zero in [(6,False),(6,True),(7,True)]:
    test(r,tail_zero)
```
