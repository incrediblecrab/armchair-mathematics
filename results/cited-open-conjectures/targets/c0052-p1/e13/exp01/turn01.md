```python
from math import comb, isqrt
from fractions import Fraction
from functools import cache
from collections import Counter
import gzip, json, os, tempfile, time
import numpy as np

start = time.monotonic()
L, R, D = 6, 20, 18
rmax = R + 1 + 2*(D+1)
states = [(a,b,c) for a in range(L+1) for b in range(L+1-a)
          for c in range(L+1-a-b)]
ix = {v:i for i,v in enumerate(states)}

# v=uU; then v=u(1+p)+u^2 S(v), where
# Q(v)=((1+v^2)q+4vs)/(1-v^2)^2, S(v)=((1+v^2)s+vq)/(1-v^2)^2.
# Numerator of Q^b S^c, indexed by (s-exponent,v-exponent).
@cache
def numerator(b,c):
    if b+c == 0:
        return {(0,0):1}
    prev = numerator(b-1,c) if b else numerator(0,c-1)
    terms = [(0,0,1),(0,2,1),(1,1,4)] if b else [(1,0,1),(1,2,1),(0,1,1)]
    ans = Counter()
    for (j,h),z in prev.items():
        for i,k,m in terms:
            ans[j+i,h+k] += z*m
    return dict(ans)

@cache
def lagrange(b,c,l):
    # Coefficient of x^n u^(n+2l) in Q(v)^b S(v)^c, x=1+p.
    h = b+c
    num = numerator(b,c)
    if l:
        deriv = Counter()
        for (j,k),z in num.items():
            if k:
                deriv[j,k-1] += k*z
            if 4*h-k:
                deriv[j,k+1] += (4*h-k)*z
        prod = Counter()
        for (j,k),z in deriv.items():
            for (i,t),m in numerator(0,l).items():
                prod[j+i,k+t] += z*m
        num = prod
    den = 2*(h+l) + bool(l)
    out = []
    for n in range(rmax+1):
        m = n+l-1 if l else n
        a = [0]*(h+l+1)
        for (j,k),z in num.items():
            if k<=m and not ((m-k)&1):
                f = comb((m-k)//2+den-1,den-1) if den else int(k==m)
                a[j] += z*f
        if l:
            f = comb(n+l-1,l-1)
            assert all(z*f % l == 0 for z in a)
            a = [z*f//l for z in a]
        out.append(a)
    return out

M = np.zeros((rmax+1,len(states),len(states)),dtype=object)
for i,(a,b,c) in enumerate(states):
    for k in range(a+1):
        for l in range(L-a-b-c+1):
            h = b+c+k+l
            seq = lagrange(b,c+k,l)
            for n in range(rmax-k-2*l+1):
                r = k+2*l+n
                for extra in range(min(n,L-h-a+k)+1):
                    f = comb(a,k)*comb(n,extra)
                    for j,z in enumerate(seq[n]):
                        if z:
                            M[r,i,ix[a-k+extra,h-j,j]] += f*z
assert np.array_equal(M[0],np.eye(len(states),dtype=int))

# Independent one-label calculation: remove the leftmost child's subtree,
# retaining the old root in the remaining plane tree.
plane = [Counter({(1,0,0):1})]
for n in range(1,17):
    dct = Counter()
    for k in range(n):
        for (ea,oa,ra),ma in plane[k].items():
            for (eb,ob,rb),mb in plane[n-k-1].items():
                dct[eb+oa+2*rb-1, ob+ea, 1-rb] += ma*mb
    plane.append(dct)
    if n>=10:
        e=n%2
        y = M[n,ix[0,0,0]] + M[n,ix[1,0,0]]
        A,B,C = (y[ix[0,5-2*j,2*j+e]] for j in range(3))
        observed = [sum(m for (ee,oe,_),m in dct.items()
                        if ee//2==n//2-5 and oe//2==j) for j in range(6)]
        expected = [A*comb(5,j) + (B*comb(3,j-1) if 1<=j<=4 else 0)
                    + (C if j in (2,3) else 0) for j in range(6)]
        assert expected==observed, (n,expected,observed)
        print("plane",n,(A,B,C),"disc",B*B-4*A*C)

# Save just the numeric transfer data for subsequent runs if needed.
fd,path = tempfile.mkstemp(prefix="quintic-transfer-",suffix=".json.gz")
with os.fdopen(fd,"wb") as raw, gzip.open(raw,"wt") as f:
    json.dump([states,M.tolist()],f,separators=(",",":"))
print("transfer artifact",path,flush=True)

def sep(Y):
    # Test w=-1/3 first. Otherwise intersect the closed intervals in z=-w>0.
    if all(9*a-3*b+c<=0 for a,b,c in Y):
        return "fixed",Fraction(1,3)
    scale = 1<<48
    lo,hi = 1,None
    for a,b,c in Y:
        if not (a or b or c):
            continue
        if not b:
            return "none",None
        if not c:
            lo = max(lo,(a*scale+b-1)//b)
        else:
            d = b*b-4*a*c
            if d<0:
                return "none",None
            s = isqrt(d*scale*scale)
            lo = max(lo,(b*scale-s+2*c-1)//(2*c))
            u = (b*scale+s)//(2*c)
            hi = u if hi is None else min(hi,u)
        if hi is not None and lo>hi+1:
            return "none",None
    if hi is None or lo<=hi:
        pt = Fraction(lo,scale) if hi is None else Fraction(lo+hi,2*scale)
        z = pt.limit_denominator(10000)
        if z>0 and all(a*z.denominator**2-b*z.numerator*z.denominator
                       +c*z.numerator**2<=0 for a,b,c in Y):
            pt=z
        return "flex",pt
    import sympy as sp
    low,high=sp.S.Zero,sp.oo
    for a,b,c in Y:
        if c:
            s=sp.sqrt(b*b-4*a*c)
            low=max(low,(b-s)/(2*c))
            high=min(high,(b+s)/(2*c))
        elif b:
            low=max(low,sp.Rational(a,b))
    return ("flex",(low+high)/2) if low<=high and high>0 else ("none",None)

for e in (0,1):
    ids = [[i for i,(a,b,c) in enumerate(states) if a+b+c<=5+e and c%2==p]
           for p in (0,1)]
    block = {(p,r):M[r][np.ix_(ids[p^(r%2)],ids[p])]
             for p in (0,1) for r in range(1,rmax+1)}
    newton = {}
    for p in (0,1):
        for r0 in (R,R+1):
            arr = np.array([block[p,r0+2*n] for n in range(D+2)],dtype=object)
            diffs=[]
            for j in range(D+1):
                v=arr[0]
                diffs.extend(v[np.any(v!=0,axis=1)])
                arr=np.diff(arr,axis=0)
            assert not np.any(arr) and np.min(diffs)>=0
            newton[p,r0]=np.array(diffs,dtype=object)
    Y0=np.array([[int(states[i]==(0,5-2*j,2*j+e)) for j in range(3)]
                 for i in ids[e]],dtype=object)
    root0,root1=(ids[0].index(ix[a,0,0]) for a in (0,1))
    direct={}
    def short(Y,total,p):
        if total in (10+e,12+e):
            a,b,c=Y[root0]+Y[root1]
            disc=b*b-4*a*c
            v=direct.setdefault(total,[0,None,None,None])
            v[0]+=1
            v[1]=disc if v[1] is None else min(v[1],disc)
            score=9*a-3*b+c
            v[2]=score if v[2] is None else max(v[2],score)
            v[3]=min(a,c) if v[3] is None else min(v[3],a,c)
            assert min(a,c)>0 and disc>0
        for r in range(1,12+e-total+1):
            short(block[p,r]@Y,total+r,p^(r%2))
    short(Y0,0,e)
    print("short words: e,N -> [count,min disc,max 9Gamma(-1/3),min(A,C)]",
          e,direct,flush=True)

    todo=[((),0,e,Y0)]
    stats=Counter()
    unresolved=[]
    flexexamples=[]
    longest_bad=(0,())
    longest_cert=(0,())
    while todo and time.monotonic()-start<225:
        tail,h,p,Y=todo.pop()
        stats["expanded"]+=1
        if h>longest_bad[0]:
            longest_bad=h,tail
        if h>=10+e and not p:
            a,b,c=Y[root0]+Y[root1]
            disc=b*b-4*a*c
            if disc<0:
                print("ACTUAL COUNTEREXAMPLE",tail,h//2-5,(a,b,c),disc,flush=True)
                break
            stats["direct inside adaptive search"]+=1
        for r0 in (R,R+1):
            kind,z=sep(newton[p,r0]@Y)
            stats["unbounded "+kind]+=1
            if kind=="none":
                unresolved.append((r0,tail))
            elif kind=="flex" and len(flexexamples)<5:
                flexexamples.append(("family",r0,tail,str(z)))
        for r in range(R-1,0,-1):
            V=block[p,r]@Y
            kind,z=sep(V)
            stats["finite "+kind]+=1
            if kind=="none":
                if h+r<=45:
                    todo.append(((r,)+tail,h+r,p^(r%2),V))
                else:
                    unresolved.append(("finite",(r,)+tail))
            elif h+r>longest_cert[0]:
                longest_cert=h+r,(r,)+tail
            if kind=="flex" and len(flexexamples)<5:
                flexexamples.append(("finite",r,tail,str(z)))
    print("adaptive",e,dict(stats),"pending",len(todo),"unresolved",len(unresolved),
          unresolved[:8],"largest expanded/finite certified",longest_bad,longest_cert,
          "sample z=-w",flexexamples,"elapsed",round(time.monotonic()-start,2),flush=True)
```
