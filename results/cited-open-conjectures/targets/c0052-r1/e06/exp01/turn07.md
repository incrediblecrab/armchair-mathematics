```python
from math import comb, gcd
from functools import reduce, lru_cache
from collections import defaultdict
import sympy as sp

# Rebuild the symmetric endpoint witnesses, including the scalar factor.
s = sp.Symbol("s")
X,Y,Z = s+2,s+1,s-1
q = X*(Y+Z)
corr = X*((Y+Z)**2+X*(Y+Z)+2*Y*Z)
for p,k in ((0,53),(1,153)):
    a = Y+Z+3*p*X
    b = (3*X*(Y+Z)+Y*Z) if p else (X*(Y+Z)+3*Y*Z)
    residual = a*q*q+k*q*(b*q.diff(s)+corr)+2*X*Y*Z*k*(
        (k-1)*q.diff(s)**2+q*q.diff(s,2))
    f = sp.Poly(sp.cancel(residual/(4*X)),s,domain=sp.ZZ)
    assert f.gcd(f.diff()).degree()==0
    seq = f.sturm()
    def V(e):
        signs = [sp.sign(g.LC())*e**g.degree() for g in seq]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    print("T_p(q^k) = 4*(s+2)*q^(k-2)*f; p,k,f descending,V-,V+:",
          p,k,f.all_coeffs(),V(-1),V(1),flush=True)

def block(r):
    n = r//2
    L = [comb(r-1-i,i) for i in range((r-1)//2+1)][::-1]
    C = [r*comb(r-i,i)//(r-i) for i in range(n+1)][::-1]
    H = {}
    for i,li in enumerate(L):
        for j in range(n-i+1):
            h,rem = divmod(li*C[j]*C[n-i-j],r)
            assert rem==0
            H[i,j] = h
    return H

def single(H,n,p):
    G = defaultdict(int)
    for (i,j),h in H.items():
        k = n-i-j
        if p:
            G[i,j+1] += (1+2*k)*h
            G[i,j] += (1+2*j)*h
            if i: G[i-1,j+1] += 2*i*h
        else:
            G[i,j] += (1+2*i)*h
            if j: G[i+1,j-1] += 2*j*h
            if k: G[i+1,j] += 2*k*h
    return G

def actual(r,k):
    H = block(r)
    for j in range(k):
        H = single(H,(r+j)//2,(r+j)%2)
    n,p = divmod(r+k,2)
    G = single(single(H,n,p),n+p,1-p)
    for (i,j),h in H.items():
        G[i+1,j] += 2*(p+n-i)*h
        G[i,j+1] += (1+2*(n-j))*h
        G[i,j] += (1+2*(i+j))*h
    assert all(v%2==0 for v in G.values())
    return n+1,{ij:v//2 for ij,v in G.items() if v}

def primitive(a):
    g = reduce(gcd,a)
    return [v//g for v in a]

@lru_cache(None)
def kernel(m):
    if m==0: return (2,)
    if m==1: return (-4,2)
    c = [0]*(m+1)
    for i,h in enumerate(kernel(m-1)):
        c[i] -= 4*h
        c[i+1] += 2*h
    for i,h in enumerate(kernel(m-2)): c[i+2] -= h
    return tuple(c)

def transform(P):
    assert P[0]>0 and P==P[::-1]
    d = len(P)-1
    if d%2:
        a = [P[0]]
        for x in P[1:-1]: a.append(x-a[-1])
        assert a[-1]==P[-1]
        P = a
    m = d//2
    c = [0]*m+[P[m]]
    for l in range(1,m+1):
        for j,h in enumerate(kernel(l)): c[m-l+j] += P[m-l]*h
    return primitive(c)

def mesh(c):
    m = len(c)-1
    if not m: return True
    assert c[0] and sum(c)
    for extra in range(3):
        k = (m-1).bit_length()+extra
        M,bits = 1<<k,1+2*k
        den = 1<<bits
        terms = [v<<(bits*(m-i)) for i,v in enumerate(c)][::-1]
        left = [j*j for j in range(M+1)]
        last = nr = 0
        for num in left+[den-j for j in reversed(left[:-1])]:
            a = terms[0]
            for b in terms[1:]: a = a*num+b
            sg = (a>0)-(a<0)
            if sg==0:
                assert 0<num<den
                nr += 1
            elif last*sg<0:
                nr += 1
            last = sg
        if nr==m: return True
    return False

# Exact adaptive fallback. Represent each open interval by the coefficients
# of (1+x)^m B((lo+hi*x)/(1+x)). Under bisection its two children are
# rev(rev(f)(1+2*x)) and f(1+2*x), up to a positive constant.
def shift1(c):
    a = list(c)
    for i in range(len(a)-2,-1,-1):
        for j in range(i,len(a)-1): a[j] += a[j+1]
    return a

def half(c):
    return primitive([v<<i for i,v in enumerate(shift1(c))])

def descartes(c):
    todo = [(shift1(c[::-1])[::-1],0)]
    count = deepest = 0
    while todo:
        a,depth = todo.pop()
        deepest = max(deepest,depth)
        signs = [v>0 for v in a if v]
        var = sum(x!=y for x,y in zip(signs,signs[1:]))
        if var<=1:
            count += var
        else:
            if depth>=256:
                return None,deepest
            mid = sum(a)
            count += int(mid==0)
            todo.extend(((half(a[::-1])[::-1],depth+1),(half(a),depth+1)))
    return count,deepest

rows = roots = 0
for r,k in ((601,12),(200,12),(130,0),(124,6),(212,0),(591,0),(585,6),(613,0)):
    D,G = actual(r,k)
    done = total = bisected = deepest = 0
    for i in range(D):
        P = [G.get((i,j),0) for j in range(D-i+1)]
        if not any(P): continue
        c = transform(P)
        if not mesh(c):
            nr,depth = descartes(c)
            bisected += 1
            deepest = max(deepest,depth)
            if nr!=len(c)-1:
                f = sp.Poly.from_list(P[::-1],s,domain=sp.ZZ)
                sf = f.sqf_part()
                seq = sf.sturm()
                vm,vp = V(-1),V(1)
                print("full-row fallback",r,k,i,"squarefree degree and variations",
                      sf.degree(),vm,vp,flush=True)
                if vm-vp<sf.degree():
                    print("COUNTEREXAMPLE composition",(r,)+(1,)*k+(2,),
                          "i",i,"descending row",f.all_coeffs(),flush=True)
                    raise SystemExit
        done += 1
        total += len(P)-1
    rows += done
    roots += total
    print("(r,1^k,2)",(r,k),"nonconstant rows, roots, adaptive rows, max depth",
          done,total,bisected,deepest,flush=True)
print("All eight compositions: nonconstant rows, certified roots",rows,roots)
```
