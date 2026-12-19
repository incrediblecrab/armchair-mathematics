```python
from collections import Counter
from functools import cache
from math import comb, gcd
from time import monotonic
import sympy as S
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_discriminant

s,w,t = S.symbols("s w t")

@cache
def block(a,b,c,r):
    e = (a,b,c)
    if r == 0:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i in range(3) if e[i])
    f = tuple(x-(i==j) for i,x in enumerate(e))
    g = tuple(x+(i!=j) for i,x in enumerate(f))
    out = dict(block(*g,r-1))
    for k,v in block(*f,r).items():
        h = tuple(x+(i==j) for i,x in enumerate(k))
        out[h] = out.get(h,0)+v
    return out

@cache
def forest(alpha):
    if not alpha:
        return {(1,0,0):1}
    out = Counter()
    for e,v in forest(alpha[:-1]).items():
        for k,b in block(*e,alpha[-1]).items():
            out[k] += v*b
    return dict(out)

def H(alpha):
    N = sum(alpha)
    out = {}
    for (a,b,c),v in forest(alpha).items():
        assert (a%2,b%2,c%2) == ((N+1)%2,N%2,N%2)
        out[a//2,b//2,c//2] = v
    assert all(out.get((a,c,b))==v and a+b+c==N//2
               for (a,b,c),v in out.items())
    return out

# Coefficient of s^{n-k} in h_w, stored as a polynomial in w.
@cache
def pattern(a,b,c):
    out = []
    for j in range(0,b+c+1,2):
        v = sum((-1)**l*comb(c,l)*comb(b,j-l)
                for l in range(max(0,j-b),min(c,j)+1))
        if v:
            out.extend((j+i,i,comb(a,i)*v) for i in range(a+1))
    return out

def pencil(A):
    n = sum(next(iter(A)))
    m = [[0]*(i+1) for i in range(n+1)]
    for e,v in A.items():
        for k,i,q in pattern(*e):
            m[k][i] += v*q
    # Odd powers in the offset difference vanish by b,c symmetry.
    return [[(i,x) for i,x in enumerate(row) if x] for row in m]

def at(m,u):
    pw = [1]
    for _ in range(len(m)-1):
        pw.append(pw[-1]*u)
    return [sum(x*pw[i] for i,x in row) for row in m]

def disc(m):
    n = len(m)-1
    d = n*(n-1)//2
    xs = [i*i for i in range(d+1)]
    def val(i):
        return int(dup_discriminant([ZZ(x) for x in at(m,i)],ZZ))
    z = [val(i) for i in range(d+1)]
    ds = []
    for k in range(d+1):
        ds.append(z[0])
        nxt = []
        for j in range(len(z)-1):
            q,r = divmod(z[j+1]-z[j], xs[j+k+1]-xs[j])
            assert r == 0
            nxt.append(q)
        z = nxt
    p = [ds[-1]]
    for j in range(d-1,-1,-1):
        p = [a-xs[j]*b for a,b in zip([0]+p,p+[0])]
        p[0] += ds[j]
    assert sum(a*(d+1)**(2*i) for i,a in enumerate(p)) == val(d+1)
    while len(p)>1 and not p[-1]:
        p.pop()
    return p

def variations(values):
    sig = [v>0 for v in values if v]
    return sum(a!=b for a,b in zip(sig,sig[1:]))

def sturm(P):
    g = P.sqf_part()
    seq = g.sturm()
    return int(g.degree()),(variations([f.LC()*(-1)**f.degree() for f in seq]),
                            variations([f.LC() for f in seq]))

def certify(A):
    m = pencil(A)
    p = disc(m)
    pts = [1]
    crit = 0
    if any(p) and not variations(p):
        method = "Descartes"
    else:
        d = len(p)-1
        left = [sum(p[j]*comb(d-j,i-j) for j in range(i+1)) for i in range(d+1)]
        right = [sum(p[j]*comb(j,i) for j in range(i,d+1)) for i in range(d+1)]
        if sum(p) and variations(left)==variations(right)==0:
            method = "split Descartes"
        else:
            if any(p):
                D = S.Poly.from_dict({(2*i,):v for i,v in enumerate(p) if v},w)
                method = "root isolation"
            else:
                h = S.Poly.from_list(at(m,w),s,domain=S.QQ.frac_field(w))
                g = h.sqf_part().monic()
                dn,dd = S.cancel(g.discriminant()).as_numer_denom()
                den = S.prod(S.cancel(v).as_numer_denom()[1] for v in g.all_coeffs())
                D = S.Poly(dn*dd*den,w)
                method = "generic squarefree"
            D = D.sqf_part()
            eps = S.Rational(1,4)
            while True:
                iv = [pair for pair,_ in D.intervals(inf=0,eps=eps) if pair!=(0,0)]
                if (not iv or iv[0][0]>0) and all(a[1]<b[0] for a,b in zip(iv,iv[1:])):
                    break
                eps /= 4
            if iv:
                pts = [iv[0][0]/2]+[(a[1]+b[0])/2 for a,b in zip(iv,iv[1:])]+[iv[-1][1]+1]
            crit = len(iv)
    cert = []
    for u in pts:
        P = S.Poly.from_list(at(m,u),s,domain=S.QQ)
        d,V = sturm(P)
        cert.append((u,d,V))
        if V[0]-V[1] < d:
            break
    return method,crit,p,cert

def comps(N):
    if not N:
        yield ()
    for r in range(1,N+1):
        for a in comps(N-r):
            yield a+(r,)

def follow(alpha):
    hist = Counter()
    for k in range(6):
        for suffix in comps(k):
            beta = alpha+suffix
            A = H(beta)
            for i in sorted({a for a,b,c in A}):
                P = S.Poly.from_dict({(b,):v for (a,b,c),v in A.items() if a==i},t)
                d,V = sturm(P)
                hist[P.degree(),d,V[0]-V[1]] += 1
                if not suffix or V[0]-V[1]<d:
                    print("ROW",beta,i,P.as_expr(),d,V,flush=True)
                if V[0]-V[1]<d:
                    return
    print("EXTENSION ROWS",sorted(hist.items()),flush=True)

alpha = (3,2,3)
A = H(alpha)
method,k,p,cert = certify(A)
print("EXAMPLE",alpha,"H",sorted(A.items()),"primitive disc ascending in w^2",
      [v//gcd(*p) for v in p],"h_1 descending",at(pencil(A),1),
      "method",method,"Sturm",cert,flush=True)

start = monotonic()
def run():
    for N in (13,14,15,16,17):
        stat = Counter()
        for alpha in comps(N):
            # B_r(x)=B_{r-1}(yz) eliminates initial cuts at 1.
            # The singleton pencils are h+2(s+w)h' and 2sh+2(s²-1)h':
            # multiply by h and use Rolle on (s+w)h² or (s²-1)h².
            if alpha[0]==1 or alpha[-1]==1:
                continue
            if monotonic()-start > 235:
                print("TIME BOUND",N,"first untested",alpha,dict(stat),flush=True)
                return
            A = H(alpha)
            method,k,p,cert = certify(A)
            stat[method] += 1
            stat["critical w>0"] += k
            stat["disc zero at 0"] += int(p[0]==0)
            for u,d,V in cert:
                stat["Sturm roots"] += V[0]-V[1]
                if V[0]-V[1]<d:
                    print("FAILED PENCIL",alpha,u,at(pencil(A),u),d,V,flush=True)
                    follow(alpha)
                    return
        assert sum(stat[k] for k in ("Descartes","split Descartes","root isolation",
                                      "generic squarefree")) == 2**(N-3)
        print("COMPLETE",N,dict(stat),"elapsed",round(monotonic()-start,1),flush=True)
run()
```
