```python
from math import comb
from fractions import Fraction as Q
from time import monotonic

# Independent flat-recursion certificate in gamma coordinates.
# K_j=(-1)^j(1+x+...+x^j)/(1+x)^j, with z=x/(1+x)^2.
# B=1/K and U=-K'/K are exponential generating functions in the leg count.
# T=B(pt)*U counts augmented tip-containing independent-leg intervals.
# At full relaxation H=B(pt)*integral(K)+T*integral(integral(K)).
start = monotonic()
R = 160
C = [[comb(n,i) for i in range(n+1)] for n in range(R+2)]

def addprod(dst, a, b, weight):
    for i, ai in enumerate(a):
        if ai:
            c = ai*weight
            for j, bj in enumerate(b):
                dst[i+j] += c*bj

K = [[1],[-1]]
for n in range(2,R+2):
    K.append([-(K[n-1][j] if j<len(K[n-1]) else 0)
              -(K[n-2][j-1] if j else 0) for j in range(n//2+1)])

B, U, E, M = [[1]], [], [None,[1]], [None]
for n in range(R+1):
    if n:
        v = [0]*(n//2+1)
        for i in range(n):
            addprod(v,B[i],K[n-i],-C[n][i])
        B.append(v)
    u = [0]*((n+1)//2+1)
    for i in range(n+1):
        addprod(u,B[i],K[n+1-i],-C[n][i])
    U.append(u)
    if n>=2:
        e = E[-1]
        E.append([(j+1)*(e[j] if j<len(e) else 0)
                  +(2*n-4*j)*(e[j-1] if j else 0)
                  for j in range((n-1)//2+1)])
    assert u == ([1] if n==0 else [0]+E[n])
    if n:
        v = K[n-1][:]
        for i in range(n-1):
            addprod(v,U[i],K[n-2-i],C[n][i])
        M.append(v)

def suffixes(r):
    # G_base = sum p^k c_k. Try the stronger Abel-summation certificate:
    # every suffix sum S_i = sum_{k>=i} c_k interlaces the Eulerian direction.
    n=len(E[r])
    s=[-a for a in E[r]]
    out=[]
    for i in range(r-1,-1,-1):
        addprod(s,B[i],M[r-i],C[r][i])
        assert s[0]==r-1 and s[-1]>0
        out.append(s[:])
    return out[::-1]

def shifted(r,ss):
    # Fallback: coefficient rows of (p-1)^j, still using the flat recursion.
    return [ss[0]]+[
        [sum(C[i-1][j-1]*ss[i][k] for i in range(j,r))
         for k in range(len(E[r]))] for j in range(1,r)]

def val(g,t):
    n=t.numerator
    h=t.denominator.bit_length()-1
    v=g[-1]
    bits=0
    for j in range(len(g)-2,-1,-1):
        bits+=h
        v=n*v+(g[j]<<bits)
    return v

def isolate(r,eg):
    d=len(eg)-1
    for lev in range(10):
        m=1<<lev
        ans=[]
        last,s=Q(0),1
        for e in range(-r-3,2*r.bit_length()+5):
            scale=-Q(2)**e/m
            for j in range(m,2*m):
                t=scale*j
                v=val(eg,t)
                if v==0:
                    continue
                sign=1 if v>0 else -1
                if sign!=s:
                    ans.append((last,t))
                    if len(ans)==d:
                        return ans
                last,s=t,sign
    raise ArithmeticError(("isolation",r))

def verify(eg,rr,br):
    for j,(near,far) in enumerate(br):
        s=(-1)**j
        def good(t):
            return all(s*val(f,t)>0 for f in rr)
        a,b=good(near),good(far)
        for step in range(50):
            if a and b:
                break
            t=(near+far)/2
            v=s*val(eg,t)
            if not v:
                a=b=good(t)
                break
            if v>0:
                near,a=t,good(t)
            else:
                far,b=t,good(t)
        if not (a and b):
            return False,j
    return True,None

strong,ordinary,unresolved=[],[],[]
for r in range(3,R+1):
    rr=suffixes(r)
    if r==7:
        # Abel weights at p=2 are 1,1,2,4,8,16,32.
        assert [sum((1 if i==0 else 2**(i-1))*v for i,v in enumerate(col))
                for col in zip(*rr)] == [384,20612,75611,17136]
        print("r=7 suffix certificate rows",rr,flush=True)
    br=isolate(r,E[r])
    ok,j=verify(E[r],rr,br)
    if ok:
        strong.append(r)
    else:
        ok2,_=verify(E[r],shifted(r,rr),br)
        (ordinary if ok2 else unresolved).append(r)
        if len(ordinary)+len(unresolved)<=4:
            print("suffix method unresolved at rank",r,"root",j,
                  "shifted method",ok2,flush=True)
    if r%20==0:
        print("through",r,"suffix passes",len(strong),"shift-only",len(ordinary),
              "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break

def runs(v):
    out=[]
    for i in v:
        if out and out[-1][1]+1==i:
            out[-1]=(out[-1][0],i)
        else:
            out.append((i,i))
    return out
print("exact suffix certificate rank ranges",runs(strong))
print("exact shifted certificate only",runs(ordinary),"unresolved",unresolved)
```
