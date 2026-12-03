```python
from itertools import permutations, accumulate
from functools import cache
from collections import Counter
from math import comb, factorial
from sympy import ZZ, symbols, interpolate
from sympy.polys.rings import ring
import json, zlib, base64

R, q, t = ring("q,t", ZZ)
sources = [(4,3,1), (4,2,2), (3,3,2)]
r, n = 6, 8

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(min(n,bound),0,-1)
                 for p in parts(n-i,i))

def dominates(a,b):
    return all(sum(a[:j]) >= sum(b[:j]) for j in range(1,len(b)+1))

shapes = [p for p in parts(8,8) if p[0]>=3 and any(dominates(l,p) for l in sources)]
delta = tuple(range(r-1,-1,-1))
perms = [(tuple(delta[j] for j in pi),
          (-1)**sum(pi[i]>pi[j] for i in range(r) for j in range(i+1,r)))
         for pi in permutations(range(r))]
eig = {p:sum((q**a*t**v for a,v in zip(p+(0,)*(r-len(p)),delta)),R.zero)
       for p in shapes}

# Multiply the first Macdonald difference operator by the Vandermonde.
# S and D extract [x^(mu+delta)] from Delta*m_nu and Delta*D_1*m_nu.
S, D = {}, {}
for mu in shapes:
    rho = tuple(a+v for a,v in zip(mu+(0,)*(r-len(mu)),delta))
    for w, sign in perms:
        beta = tuple(a-b for a,b in zip(rho,w))
        if min(beta)<0:
            continue
        nu = tuple(sorted((a for a in beta if a),reverse=True))
        if nu not in eig:
            continue
        key = mu,nu
        S[key] = S.get(key,0)+sign
        D[key] = D.get(key,R.zero)+sign*sum((q**a*t**v for a,v in zip(beta,w)),R.zero)
    assert S[mu,mu]==1 and D[mu,mu]==eig[mu]

@cache
def hl(shape,content):
    # [m_content]P_shape(t), by the horizontal-strip tableau formula.
    if not content:
        return R.one if not shape else R.zero
    total = R.zero
    for v in parts(sum(shape)-content[-1],shape[0]):
        if len(v)>len(shape):
            continue
        if not all(shape[i]>=(v[i] if i<len(v) else 0)>=
                   (shape[i+1] if i+1<len(shape) else 0) for i in range(len(shape))):
            continue
        added = {j for j in range(1,shape[0]+1)
                 if sum(a>=j for a in shape)>sum(a>=j for a in v)}
        weight = R.one
        for j in set(v):
            if j not in added and j+1 in added:
                weight *= 1-t**v.count(j)
        total += weight*hl(v,content[:-1])
    return total

data = {}
for lam in sources:
    c = R.one
    for i,row in enumerate(lam):
        for j in range(1,row+1):
            c *= 1-q**(row-j)*t**(1+sum(a>=j for a in lam[i+1:]))
    mon, hall = {}, {}
    for mu in shapes:
        if not dominates(lam,mu):
            continue
        if mu == lam:
            mon[mu] = c
        else:
            acc = sum(((D.get((mu,v),R.zero)-eig[lam]*S.get((mu,v),0))*val
                       for v,val in mon.items()),R.zero)
            den = eig[lam]-eig[mu]
            mon[mu] = acc.exquo(den)
            assert mon[mu]*den == acc
        assert hl(mu,mu)==R.one
        hall[mu] = mon[mu]-sum((val*hl(v,mu) for v,val in hall.items()
                                if dominates(v,mu)),R.zero)
        if mu!=lam:
            terms = sorted((int(A),int(b),int(s)) for (A,b),s in hall[mu].items())
            assert terms and min(A for A,b,s in terms)>0
            data[lam,mu]=terms
assert len(data)==19

def exact_coeff(F,k,d):
    return sum(s*comb(d-A*k-b+7,7) for A,b,s in F if A*k+b<=d)

def sequence(F,k):
    last = max(A*k+b for A,b,s in F)
    v = [0]*(last+1)
    for A,b,s in F:
        v[A*k+b]+=s
    for _ in range(8):
        v=list(accumulate(v))
    assert not any(v[-8:])
    return v

# Convert a degree <=7 polynomial given on the integer simplex to ordinary
# monomial coefficients, scaled by 7!, using mixed forward differences.
fall=[[1]]
for i in range(7):
    p=fall[-1]
    fall.append([(-i*(p[j] if j<len(p) else 0)+(p[j-1] if j else 0))
                 for j in range(len(p)+1)])

@cache
def stencil(i,j):
    return [(u,v,(-1)**(i+j-u-v)*comb(i,u)*comb(j,v))
            for u in range(i+1) for v in range(j+1)]

def power_coeff(values,dim):
    p=Counter()
    for i in range(8):
        for j in range(8-i if dim==2 else 1):
            diff=sum(s*values[u,v] for u,v,s in stencil(i,j))
            if diff:
                c=diff*(factorial(7)//(factorial(i)*factorial(j)))
                for a,x in enumerate(fall[i]):
                    for b,y in enumerate(fall[j]):
                        p[a,b]+=c*x*y
    return {e:c for e,c in p.items() if c}

stats=Counter()
fails=[]
witnesses=[]
rows=[]
for (lam,mu),F in data.items():
    # The moment identities make the fully active binomial polynomial zero
    # identically, not merely at the small k sampled below.
    assert all(sum(s*A**i*b**j for A,b,s in F)==0
               for i in range(8) for j in range(8-i))
    a=-8
    B=max(b for A,b,s in F)+8
    K=B-a
    top=max(A for A,b,s in F)
    for k in range(1,K):
        v=sequence(F,k)
        stats["finite degrees"]+=len(v)
        if min(v)<0:
            d=next(i for i,c in enumerate(v) if c<0)
            witnesses.append((lam,mu,k,d,v[d]))
    tab=[sequence(F,K+i) for i in range(8)]
    def val(h,d):
        v=tab[h]
        return v[d] if 0<=d<len(v) else 0
    before=len(fails)
    for A in range(top+1):
        # Narrow bands: d=Ak+s; enumerating integer s loses no integer d.
        for s in range(a,B+1):
            vals={(u,0):val(u,A*(K+u)+s) for u in range(8)}
            p=power_coeff(vals,1)
            stats["lines"]+=1
            if not p:
                stats["zero lines"]+=1
            elif min(p.values())<0:
                fails.append((lam,mu,"line",A,s,p))
        if A==top:
            continue
        # The whole growing gap, including both boundaries, is one quadrant:
        # x=d-Ak-B, y=(A+1)k+a-d, k=K+x+y.
        vals={(u,v):val(u+v,A*(K+u+v)+B+u)
              for u in range(8) for v in range(8-u)}
        p=power_coeff(vals,2)
        stats["cones"]+=1
        if not p:
            stats["zero cones"]+=1
        elif min(p.values())<0:
            fails.append((lam,mu,"cone",A,B,p))
    rows.append((lam,mu,K,top,len(fails)-before))
print("PAIR RESULTS (lambda,mu,K,max A,unresolved certificates):")
for row in rows:
    print(*row)
print("COUNTS",dict(stats),"UNRESOLVED",len(fails),"FINITE NEGATIVES",witnesses[:10])
print("FIRST UNRESOLVED",fails[:4])
F=data[(4,3,1),(3,2,1,1,1)]
assert all(exact_coeff(F,k,3*k)==3*k*k+4 for k in range(22,31))
m=symbols('m')
M=max(b for A,b,s in F)+1
print("INTERIOR EXAMPLE (431,32111), k=2m, d=7m, m >=",M,":",
      interpolate([(i,exact_coeff(F,2*i,7*i)) for i in range(M,M+8)],m).expand())
if fails or witnesses:
    payload=[[l,m,F] for (l,m),F in data.items()]
    print("NUMERATORS",base64.b85encode(zlib.compress(json.dumps(payload,separators=(',',':')).encode(),9)).decode())
```
