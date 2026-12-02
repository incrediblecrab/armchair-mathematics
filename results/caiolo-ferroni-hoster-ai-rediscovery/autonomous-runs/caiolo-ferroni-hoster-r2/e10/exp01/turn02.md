```python
from math import comb, factorial, gcd
from functools import cache, reduce
from fractions import Fraction
from collections import Counter
import sympy as sp
import time

@cache
def G(q,i,j):
    return 1 if j in (0,i) else G(q,i-1,j-1)+q**j*G(q,i-1,j)

@cache
def J(d):
    return tuple((-1)**j*comb(d-j,j) for j in range(d//2+1))

def ax(out,f,w):
    if w:
        for j,z in enumerate(f):
            out[j]+=w*z

def gapadd(out,f,g,top,w):
    assert g>0
    if not g%2:
        w=-w
    for b,y in enumerate(J(g-int(top))):
        for j,z in enumerate(f):
            out[b+j]+=y*w*z

@cache
def mixed(q,i,b):
    if i+b==0:
        return (1,)
    rows=[[0]*(k//2+1) for k in range(i+b)]
    for j in range(i+1):
        for l in range(b+1-(j==i)):
            ax(rows[j+l],mixed(q,j,l),G(q,i,j)*comb(b,l))
    f=[0]*((i+b)//2+1)
    for k,row in enumerate(rows):
        gapadd(f,row,i+b-k,False,1)
    return tuple(f)

# T[p,z] multiplies binom(n,p)binom(m,z). A whole-block transition
# introduces that block's binomial only once, so no binomial products
# in the same variable need linearization.
def tensor(a,s,h,q):
    r=a+s+h
    A,B=s+a-1,h+a-1
    @cache
    def core(R,top,b,I):
        f=[0]*((R-int(top))//2+1)
        for i in range(I+1):
            gapadd(f,mixed(q,i,b),R-i-b,top,G(q,a,i))
        return tuple(f)
    def base(R,top,p,z):
        I=(a if p<s and z<h else a-1-max(p-s,0)-max(z-h,0))
        return core(R,top,p+z,I)
    def border(first):
        K,L=(s,h) if first else (h,s)
        rows=[]
        for l in range(L):
            R=a+K+l
            row=[]
            for p in range(K+a):
                f=[0]*(R//2+1)
                for k in range(l+1):
                    P,Z=(p,k) if first else (k,p)
                    ax(f,base(R,False,P,Z),comb(l,k))
                for k in range(l):
                    gapadd(f,rows[k][p],l-k,False,comb(l,k))
                row.append(tuple(f))
            rows.append(row)
        return rows
    S,H=border(True),border(False)
    T=[]
    for p in range(A+1):
        row=[]
        for z in range(B+1):
            f=list(base(r,True,p,z))
            if z<h:
                gapadd(f,S[z][p],h-z,True,1)
            if p<s:
                gapadd(f,H[p][z],s-p,True,1)
            row.append(tuple(f))
        T.append(row)
    return T

def at(T,n,m):
    f=[0]*len(T[0][0])
    for p,row in enumerate(T):
        for z,cell in enumerate(row):
            ax(f,cell,comb(n,p)*comb(m,z))
    return tuple(f)

def shift_first(T,N):
    U=[]
    for p,row in enumerate(T):
        new=[[0]*len(f) for f in row]
        for k in range(p,len(T)):
            w=comb(N,k-p)
            for z,cell in enumerate(T[k]):
                ax(new[z],cell,w)
        U.append(new)
    return U

def trans(T):
    return list(zip(*T))

def collapse(T,M):
    out=[]
    for row in T:
        f=[0]*len(row[0])
        for z,cell in enumerate(row):
            ax(f,cell,comb(M,z))
        out.append([f])
    return out

def prim(f):
    g=reduce(gcd,f)
    return tuple(z//g for z in f)

# At q=1, all Gaussian flag counts become Boolean flag counts. For
# n<=2(s+a), m<=2(h+a), the unsigned chain sum is bounded by
# (r+1)^(5r+1), by recording entry times in a universe of <=5r elements.
# The J products have l1 norm <=2^r, and extracting either shifted
# binomial coefficient by finite differences costs at most 2^(2r).
# The same bound works when folding a constant m=h+e for e<=a+h;
# below, the additional 16 elements cover every chosen larger e.
bits=((18**(5*17+1+16))*(2**(3*17))).bit_length()+3
Q=1<<bits

def qhead(x):
    sign=1 if x>0 else -1
    x=abs(x)
    d=x.bit_length()//bits
    unit=1<<(bits*d)
    b=(x+unit//2)//unit
    assert b>0 and 2*abs(x-b*unit)<unit
    return d,sign*b

# Pareto pruning in (degree in q, exponent of the faster block, sum
# of block exponents) is valid for u>v>0. For v=0 the collapsed table
# contains only z=0. Keep all equalities on the exposed faces.
def support(T):
    out=[[] for _ in T[0][0]]
    for p,row in enumerate(T):
        for z,cell in enumerate(row):
            for j,x in enumerate(cell):
                if x:
                    d,b=qhead(x)
                    out[j].append((d,p,z,Fraction(b,factorial(p)*factorial(z))))
    def pareto(row):
        return [v for v in row if not any(
            w!=v and w[0]>=v[0] and w[1]>=v[1] and w[1]+w[2]>=v[1]+v[2]
            for w in row)]
    return [pareto(row) for row in out]

def heads(supp,c,e,u,v):
    ans=[]
    for row in supp:
        d=max(k+p*u+z*v for k,p,z,b in row)
        b=sum(b*c**p*e**z for k,p,z,b in row if k+p*u+z*v==d)
        assert b>0, ("leading cancellation",u,v,c,e,row)
        ans.append((d,b))
    return ans

def faces(lead):
    hull=[]
    for j,(d,b) in enumerate(lead):
        while len(hull)>1:
            i,k=hull[-2:]
            if (lead[k][0]-lead[i][0])*(j-k)>(d-lead[k][0])*(k-i):
                break
            hull.pop()
        hull.append(j)
    for i,k in zip(hull,hull[1:]):
        lam=Fraction(lead[i][0]-lead[k][0],k-i)
        power=lead[i][0]+i*lam
        f=[lead[j][1] if lead[j][0]+j*lam==power else Fraction(0)
           for j in range(i,k+1)]
        den=reduce(sp.ilcm,(b.denominator for b in f),1)
        yield lam,i,prim(tuple(int(den*b) for b in f))

t=sp.Symbol("t")
@cache
def check(f):
    P=sp.Poly.from_list(f[::-1],gens=t,domain=sp.ZZ)
    S=P.sqf_part()
    neg=int(S.count_roots(-sp.oo,0))
    real=neg if f[0]>0 and min(f)>=0 else int(S.count_roots(-sp.oo,sp.oo))
    return P.degree(),S.degree(),neg,real

def H(f,r):
    return tuple(sum(b*comb(r-1-2*j,k-j) for j,b in enumerate(f)
                     if 0<=k-j<=r-1-2*j) for k in range(r))

def witness(a,s,h,c,e,u,v):
    for d in range(1,33):
        q=2**d
        g=at(tensor(a,s,h,q),s+c*q**u,h+e*q**v)
        deg,sqd,neg,real=check(prim(g))
        if sqd!=real:
            hp=H(g,a+s+h)
            print("FINITE WITNESS", (a,s,h,c,e,u,v),q,
                  "H* ascending",hp,"H* certificate",check(prim(hp)),flush=True)
            return True
    return False

assert at(tensor(3,2,4,2),4,8)==(7518,2084141,34141342,76099108,13889709)
# The faster growing block is always the first, so include asymmetric
# splits in both orientations. Order ranks cyclically to cover extremes.
splits=[(1,1),(1,2),(2,1),(2,2),(1,3),(3,1),(2,3),(3,2),
        (1,4),(4,1),(3,3),(1,5),(5,1),(2,4),(4,2)]
ranks=[17,9,16,10,15,11,14,12,13]
pref=[(1,1),(1,7),(7,1),(2,3)]
hist=Counter()
slopes=Counter()
nr=npat=finite=0
multiscale=None
repeat=None
start=time.monotonic()
for s,h in splits:
    for r in ranks:
        a=r-s-h
        if a<2:
            continue
        T=tensor(a,s,h,Q)
        U=shift_first(T,s+a)
        pos=support(trans(shift_first(trans(U),h+a)))
        zero={e:support(collapse(U,h+e)) for e in {e for c,e in pref}}
        us=sorted({1,2,3,4,5,max(1,a-2),a-1,a,a+1,a+4,2*a+1})
        for u in us:
            for v in sorted({0,1,u//2,u-1}):
                if not 0<=v<u:
                    continue
                for c,e in pref:
                    lead=heads(pos if v else zero[e],c,e,u,v)
                    fs=list(faces(lead))
                    par=(a,s,h,c,e,u,v)
                    for lam,i,f in fs:
                        cert=check(f)
                        hist[cert]+=1
                        slopes[lam]+=1
                        if cert[1]!=cert[3]:
                            print("NONREAL LIMIT",par,lam,i,f,cert,flush=True)
                            if witness(*par):
                                raise SystemExit
                        if repeat is None and cert[1]<cert[0]:
                            repeat=(par,fs,cert)
                            print("first nonsimple limit",repeat,flush=True)
                    if len(fs)>1 and multiscale is None:
                        multiscale=(par,lead,fs)
                        print("first multiscale",multiscale,flush=True)
                    nr+=1
        T2=tensor(a,s,h,2)
        for c,e,u,v in [(1,1,1,0),(2,3,3,1),(7,1,a+1,a-1)]:
            f=at(T2,s+c*2**u,h+e*2**v)
            cert=check(prim(f))
            if cert[1]!=cert[3]:
                hp=H(f,r)
                print("FINITE WITNESS",a,s,h,c,e,u,v,2,hp,check(prim(hp)),flush=True)
                raise SystemExit
            assert cert[0]==cert[2]
            finite+=1
        npat+=1
        if time.monotonic()-start>225:
            break
    print("through split",s,h,"patterns",npat,"rays",nr,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>225:
        break
print("patterns",npat,"rays",nr,"finite",finite,"distinct Sturm tests",check.cache_info(),
      "face counts",sorted(hist.items()),"slope counts",sorted(slopes.items()),
      "first repeated face",repeat,flush=True)
```
