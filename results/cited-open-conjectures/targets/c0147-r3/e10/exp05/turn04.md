```python
from math import factorial, prod
from collections import Counter
from itertools import permutations, product, accumulate
from fractions import Fraction
from time import monotonic
from hashlib import sha256
import ctypes as ct
import ctypes.util

# Use integer slopes: the canonical remainder modulo q^k-t is obtained
# by replacing q^d in F(q,q^k) by q^(d mod k) t^(d//k).
# Consequently slopes 1,...,m suffice as soon as m(m+1)/2 > deg_q F.
try:
    from gmpy2 import mpz, mpq
    bigmul = lambda x,y: int(mpz(x)*mpz(y))
except ImportError:
    mpq = Fraction
    lib = ct.CDLL(ct.util.find_library("gmp"))
    class Z(ct.Structure):
        _fields_ = [("alloc",ct.c_int),("size",ct.c_int),("limbs",ct.c_void_p)]
    PZ = ct.POINTER(Z)
    def gm(n,args,ret=None):
        f=getattr(lib,"__gmpz_"+n)
        f.argtypes,f.restype=args,ret
        return f
    init,clear=gm("init",[PZ]),gm("clear",[PZ])
    imp=gm("import",[PZ,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p])
    expz=gm("export",[ct.c_void_p,ct.POINTER(ct.c_size_t),ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,PZ],ct.c_void_p)
    mulz=gm("mul",[PZ,PZ,PZ])
    def bigmul(x,y):
        if min(x.bit_length(),y.bit_length())<8000: return x*y
        a,b,c=Z(),Z(),Z()
        for z in (a,b,c): init(ct.byref(z))
        for z,v in ((a,x),(b,y)):
            u=abs(v).to_bytes((v.bit_length()+7)//8,"little")
            imp(ct.byref(z),len(u),-1,1,0,0,u)
        mulz(ct.byref(c),ct.byref(a),ct.byref(b))
        buf=ct.create_string_buffer((x.bit_length()+y.bit_length()+7)//8)
        sz=ct.c_size_t()
        expz(buf,ct.byref(sz),-1,1,0,0,ct.byref(c))
        for z in (a,b,c): clear(ct.byref(z))
        v=int.from_bytes(buf.raw[:sz.value],"little")
        return -v if (x<0)!=(y<0) else v

class Model:
    def __init__(self,s):
        r=3*s
        self.s,self.r,self.n=s,r,3*r
        n=self.n
        self.mu=mu=(r+1,r,r-1)
        self.cells=[(h-j-1,sum(u>j for u in mu[i+1:]))
                    for i,h in enumerate(mu) for j in range(h)]
        self.B=sum(a for a,l in self.cells)
        self.T=sum(l+1 for a,l in self.cells)
        # Alternant for (3^r) has at most r! terms. Each weight beta
        # has product(beta_i!) >= (3!)^r by convexity. Apply (2.5).
        self.bound=factorial(r)*2**n*factorial(n)//6**r
        self.bytewidth=((2*(self.T+1)*self.bound).bit_length()+7)//8
        self.q=1<<(8*self.bytewidth)
        self.upper=U=sorted((a,b,n-a-b) for a in range(mu[0],n+1)
                            for b in range(n-a+1)
                            if a>=b>=n-a-b and a+b>=mu[0]+mu[1])
        lookup={v:i for i,v in enumerate(U)}
        self.rows=[]
        for idx,v in enumerate(U):
            M,D=Counter(),Counter()
            for beta in set(permutations(v)):
                for c in product((0,1),repeat=3):
                    picks=tuple(edge[h] for edge,h in zip(((0,1),(0,2),(1,2)),c))
                    counts=tuple(picks.count(i) for i in range(3))
                    eta=tuple(beta[i]+counts[i]+i-2 for i in range(3))
                    j=lookup.get(eta)
                    if j is None: continue
                    assert j<=idx
                    sign=(-1)**sum(c)
                    M[j]+=sign
                    if j<idx:
                        for i in range(3): D[j,beta[i],counts[i]]+=sign
            assert M[idx]==1
            self.rows.append(([(j,w) for j,w in M.items() if w and j<idx],
                              [(j,e,h,w) for (j,e,h),w in D.items() if w]))
    def raw(self,k):
        q,n,r=self.q,self.n,self.r
        t=q**k
        qp=[q**i for i in range(n+2*k+3)]
        E=sum(qp[h+(2-i)*k] for i,h in enumerate(self.mu))
        phi,pm=[],[]
        for idx,(v,(M,D)) in enumerate(zip(self.upper,self.rows)):
            old=sum((w*phi[j] for j,w in M),mpq(0))
            if idx:
                co=Counter()
                for j,e,h,w in D: co[j]+=w*qp[e+k*h]
                ev=sum(qp[h+(2-i)*k] for i,h in enumerate(v))
                y=(sum((c*phi[j] for j,c in co.items() if c),mpq(0))-E*old)/(E-ev)
            else: y=mpq(1)
            phi.append(y)
            pm.append(y+old)
        e=[1]
        for j in range(1,r+3):
            a,rem=divmod(e[-1]*(t-qp[j-1]),qp[j]-1)
            assert rem==0
            e.append(a)
        # y3=1. Exponents of y1 are <=min(n,3k) in each final
        # Jacobi-Trudi determinant product, so this stride is injective.
        stride=min(n,3*k)+1
        L=(n*((k-1)*(q.bit_length()-1)+3)+7)//8+1
        def ep(h):
            out=bytearray((stride*min(k,h)+min(k,h)+1)*L)
            for b in range(min(k,h)+1):
                for a in range(max(0,h-b-k),min(k,h-b)+1):
                    j=(a+stride*b)*L
                    out[j:j+L]=(e[a]*e[b]*e[h-a-b]).to_bytes(L,"little")
            return int.from_bytes(out,"little")
        A,B,C,D,H=map(ep,range(r-2,r+3))
        S=(bigmul(C,bigmul(C,C)-bigmul(B,D))+
           bigmul(D,bigmul(A,D)-bigmul(B,C))+
           bigmul(H,bigmul(B,B)-bigmul(A,C)))
        data=S.to_bytes((S.bit_length()+7)//8,"little")
        acc=mpq(0)
        for (a,b,c),p in zip(self.upper,pm):
            if a>=stride: continue
            j=(a+stride*b)*L
            acc+=p*int.from_bytes(data[j:j+L],"little")
        acc*=prod(1-qp[a+1+k*l] for a,l in self.cells)
        assert acc.denominator==1
        return int(acc.numerator)
    def line(self,k):
        y=self.raw(k)
        w,q=self.bytewidth,self.q
        N=self.B+k*self.T+1
        data=abs(y).to_bytes(N*w,"little")
        out=[]
        carry=0
        for pos in range(0,len(data),w):
            v=int.from_bytes(data[pos:pos+w],"little")+carry
            carry=int(2*v>=q)
            v-=carry*q
            assert abs(v)<=(self.T+1)*self.bound
            out.append(-v if y<0 else v)
        assert not carry
        return out

def trim(f):
    while f and not f[-1]: f.pop()
    return f

def spec(H,k):
    f=[0]*(1+max((a+k*i for a,i in H),default=0))
    for (a,i),v in H.items(): f[a+k*i]+=v
    return trim(f)

def line_div(f,j,k):
    assert k>j and not any(f[:j])
    f=f[j:]
    h=k-j
    for d in range(h,len(f)): f[d]+=f[d-h]
    assert not any(f[-h:])
    return trim(f)

def restore(W,j,U):
    v=Counter(U)
    for (a,i),x in W.items():
        v[a+j,i]+=x
        v[a,i+1]-=x
    return {p:x for p,x in v.items() if x}

def normalize(f,power):
    for _ in range(power):
        f=list(accumulate(f))
        if f: assert f.pop()==0
    return f

def diff(xs):
    while xs:
        yield xs[0]
        xs=[y-x for x,y in zip(xs,xs[1:])]

def certificate(H,power,start):
    b,top=map(max,zip(*H))
    small,large=Counter(),Counter()
    sign=lambda x:(x>0)-(x<0)
    tail={}
    for k in range(start,b+power+2):
        f=normalize(spec(H,k),power)
        if k<=b: small.update(map(sign,f))
        else: tail[k]=f
    def at(j,k,r):
        f=tail[k]
        d=j*k+r
        return f[d] if d<len(f) else 0
    mx=0
    for j in range(top+1):
        for r in range(b+1):
            a=list(diff([at(j,b+1+u,r) for u in range(power)]))
            large.update(map(sign,a))
            mx=max(mx,max(a))
        rows=[list(diff([at(j,b+2+u+v,b+1+v) for v in range(power-u)]))
              for u in range(power)]
        for v in range(power):
            a=list(diff([row[v] for row in rows[:power-v]]))
            large.update(map(sign,a))
            mx=max(mx,max(a))
    print("cutoff, finite signs, Newton signs, max Newton:",b,small,large,mx,flush=True)
    return not(small[-1] or large[-1])

def run(s):
    tm=monotonic()
    E=Model(s)
    print("s, B,T, bytewidth, upper size:",s,E.B,E.T,E.bytewidth,len(E.upper),flush=True)
    rems=[]
    k=0
    while k*(k+1)//2<=E.B:
        k+=1
        f=trim(E.line(k))
        if k<=s: assert not f
        orig=list(f)
        for j,U in enumerate(rems,1):
            z=spec(U,k)
            if len(f)<len(z): f += [0]*(len(z)-len(f))
            for d,x in enumerate(z): f[d]-=x
            f=line_div(trim(f),j,k)
        rems.append({(d%k,d//k):x for d,x in enumerate(f) if x})
        if k<=s+1 or k%3==0:
            print("s, slope, F_k nonzeros, elapsed:",s,k,sum(x!=0 for x in orig),
                  round(monotonic()-tm,2),flush=True)
    H={}
    for j in range(k,s,-1): H=restore(H,j,rems[j-1])
    R=H
    for j in range(s,0,-1): H=restore(H,j,{})
    F=H
    assert all(0<=a<=E.B and 0<=i<=E.T and abs(x)<=E.bound and
               F.get((E.B-a,E.T-i))==(-1)**E.n*x for (a,i),x in F.items())
    print("s, zero remainders through, F terms/max, R bidegree/terms/max:",s,s,len(F),
          max(map(abs,F.values())),tuple(map(max,zip(*R))),len(R),max(map(abs,R.values())),flush=True)
    passed=certificate(R,E.n-s,s+1)
    if not passed: passed=certificate(F,E.n,s+1)
    print("s, all-k certificate:",s,passed,flush=True)
    for k in (s+1,37,max(a for a,i in R)+1):
        f=normalize(spec(F,k),E.n)
        ds=[d for d,x in enumerate(f) if x]
        d=(E.B+k*E.T-E.n)//2
        print("k, support/first/last, center degree/value, gaps, negative count:",k,
              (ds[0],ds[-1],f[ds[0]],f[ds[-1]]),(d,f[d]),ds[-1]-ds[0]+1-len(ds),
              sum(x<0 for x in f),flush=True)
    print("s, total seconds:",s,round(monotonic()-tm,2),flush=True)

for s in (3,4):
    run(s)
```
