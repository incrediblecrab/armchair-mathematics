```python
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

# Complex cores: zero, isotropic point, anisotropic point, tangent,
# secant, whole complex space. d is the rational dimension.
w = (0, 1, 1, 2, 2, 3)
types = sorted((d, h) for h in range(6) for d in range(2*w[h], 4+w[h]))
top = len(types)-1
K = 5

@cache
def gaussian(n, k, q):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return gaussian(n-1,k-1,q) + q**k*gaussian(n-1,k,q)

@cache
def geometry(q):
    s = (0, 1, 0, 1, q+1, q**3+1)
    def complex_count(h,g):
        if g == 0 or g == h: return 1
        if w[g] >= w[h]: return 0
        if h in (3,4):
            return s[h] if g == 1 else q*q+1-s[h]
        assert h == 5
        return s[h] if g in (1,3) else q**4+q*q+1-s[h]
    N = {}
    for i,(d,h) in enumerate(types):
        for j,(e,g) in enumerate(types):
            if e>d or w[g]>w[h]: continue
            c = complex_count(h,g)*sum(
                (-1)**a*q**(a*(a-1))*gaussian(w[h]-w[g],a,q*q)
                *gaussian(d-2*(w[g]+a),e-2*(w[g]+a),q)
                for a in range(w[h]-w[g]+1))
            if c: N[i,j] = c
        for e in range(d+1):
            assert sum(N.get((i,j),0) for j,(f,g) in enumerate(types) if e==f)==gaussian(d,e,q)
    return N,s

def gamma(q,m,check=False):
    N,s = geometry(q)
    # P = V S in descending matrix orientation. S counts chosen labels
    # spanning the upper rational space over the lower one; V counts
    # choices leaving its lower rational core unchanged.
    V, S = {}, {}
    for i,(d,h) in enumerate(types):
        for j in range(i,-1,-1):
            if (i,j) not in N: continue
            if i==j:
                V[i,j]=S[i,j]={0:1}
                continue
            e,g=types[j]
            n=m*(s[h]-s[g])
            p=[N[i,j]*comb(n,a) for a in range(K+1)]
            for l in range(j+1,i):
                if (i,l) not in V or (l,j) not in S: continue
                for a,u in V[i,l].items():
                    for b,v in S[l,j].items():
                        if a+b<=K: p[a+b]-=u*v
            assert min(p)>=0,(q,m,i,j,p)
            V[i,j]={a:z for a,z in enumerate(p) if z and a<d-e}
            S[i,j]={a:z for a,z in enumerate(p) if z and a>=d-e}
    # Lower interval of a flat with k visible labels is M(core) x Boolean(k).
    F,flags={},{}
    for r in range(7):
        for i,(d,h) in enumerate(types):
            b=r-d
            if b<0: continue
            if r==0:
                F[i,b]=[1]; flags[i,b]={0:1}
                continue
            lowers={}
            for j in range(i+1):
                for a,z in V.get((i,j),{}).items():
                    for t in range(b+1):
                        key=(j,a+t)
                        if key!=(i,b):
                            lowers[key]=lowers.get(key,0)+z*comb(b,t)
            # F = T^{-1}, T_ST=(-1)^gap (1+...+x^gap).
            f=[0]*(r+1)
            for key,z in lowers.items():
                gap=r-types[key[0]][0]-key[1]
                weight=-z*(-1)**gap
                for a,y in enumerate(F[key]):
                    for t in range(gap+1): f[a+t]+=weight*y
            F[i,b]=f
            if check:
                ff={0:1}
                for key,z in lowers.items():
                    rr=types[key[0]][0]+key[1]
                    if not rr: continue
                    for mask,v in flags[key].items():
                        u=mask|(1<<(rr-1))
                        ff[u]=ff.get(u,0)+z*v
                flags[i,b]=ff
            if (i,b)==(top,0):
                # H* = F Z(-x).
                H=f[:]
                for key,z in lowers.items():
                    gap=r-types[key[0]][0]-key[1]
                    for a,y in enumerate(F[key]): H[a+gap]+=z*(-1)**gap*y
                assert H[6]==0 and H[:6]==H[:6][::-1]
                A=H[0]; B=H[1]-5*A; C=H[2]-10*A-3*B
                if check:
                    gg=[0,0,0]
                    for missing in range(16):
                        if missing & (missing<<1): continue
                        mask=31^missing
                        gg[missing.bit_count()]+=sum(
                            v*(-1)**(mask.bit_count()-sub.bit_count())
                            for sub,v in flags[i,b].items() if sub&mask==sub)
                    assert gg==[A,B,C]
                return A,B,C

def diffs(seq):
    out=[]
    while seq:
        out.append(seq[0]); seq=[v-u for u,v in zip(seq,seq[1:])]
    return out

mvar=sp.symbols('m')
def newton_poly(ns):
    return sp.Poly(sum(c*sp.prod(mvar-i for i in range(k))/sp.factorial(k)
                       for k,c in enumerate(ns)),mvar)

def extrap(ns,n): return sum(c*comb(n,i) for i,c in enumerate(ns))

rows={}
for q in range(2,63):
    samples=[gamma(q,m,check=q<=4) for m in range(6)]
    ns=list(map(diffs,map(list,zip(*samples))))
    rows[q]=ns
    assert tuple(extrap(u,7) for u in ns)==gamma(q,7)
    if q<=4:
        pp=list(map(newton_poly,ns))
        D=pp[1]**2-4*pp[0]*pp[2]
        print("q =",q,"gamma coefficients in binom(m,k):",ns)
        print(" D real isolators (multiplicities):",D.intervals(eps=sp.Rational(1,8)))
        A,B,C=samples[1]
        print(" m=1:",(A,B,C),"D =",B*B-4*A*C,"D/B² =",Fraction(B*B-4*A*C,B*B))
        print(" m->infinity D/B² =",Fraction(ns[1][-1]**2-4*ns[0][-1]*ns[2][-1],ns[1][-1]**2))

# A rational flag has q-degree <=15; choosing k visible labels adds
# at most 3k. Across a chain the strict rank gaps allow total k<=5.
# Thus gamma degrees <=(30,5), and discriminant degrees <=(60,10).
def value(q,m,which):
    A,B,C=(extrap(v,m) for v in rows[q])
    D=B*B-4*A*C
    return (A,B,C,D,4*D-B*B)[which]
for which,name in enumerate(("A","B","C","D","4D-B²")):
    bound,mbound=(30,5) if which<3 else (60,10)
    qq=range(2,bound+3)
    md=[diffs([value(q,m,which) for m in range(1,mbound+2)]) for q in qq]
    joint=[diffs(list(col)) for col in zip(*md)]
    coeff=[z for col in joint for z in col]
    if which<3:
        for q in (33,48,62):
            assert all(extrap(col,q-2)==v for col,v in zip(joint,diffs([value(q,m,which) for m in range(1,mbound+2)])))
    print(name,"origin",coeff[0],"positive/zero/negative",
          (sum(z>0 for z in coeff),coeff.count(0),sum(z<0 for z in coeff)),
          "minimum",min(coeff),"max nonzero q-degree",max(i for col in joint for i,z in enumerate(col) if z))
```
