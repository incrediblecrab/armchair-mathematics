```python
from pathlib import Path
src = r'''
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate, permutations, product
from math import factorial, prod
import ctypes as ct
import ctypes.util
import sympy as sp
import time

# GMP is only a faster implementation of exact integer multiplication.
lib = ct.CDLL(ct.util.find_library("gmp"))
class Z(ct.Structure):
    _fields_ = [("alloc",ct.c_int),("size",ct.c_int),("limbs",ct.c_void_p)]
def gm(name,args,rest=None):
    f = getattr(lib,"__gmpz_"+name)
    f.argtypes, f.restype = args, rest
    return f
PZ = ct.POINTER(Z)
init, clear = gm("init",[PZ]), gm("clear",[PZ])
imp = gm("import",[PZ,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p])
expz = gm("export",[ct.c_void_p,ct.POINTER(ct.c_size_t),ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,PZ],ct.c_void_p)
mulz = gm("mul",[PZ,PZ,PZ])
def mul(x,y):
    if min(x.bit_length(),y.bit_length()) < 8000:
        return x*y
    a,b,c = Z(),Z(),Z()
    for z in (a,b,c): init(ct.byref(z))
    for z,v in ((a,x),(b,y)):
        data = abs(v).to_bytes((v.bit_length()+7)//8,"little")
        imp(ct.byref(z),len(data),-1,1,0,0,data)
    mulz(ct.byref(c),ct.byref(a),ct.byref(b))
    buf = ct.create_string_buffer((x.bit_length()+y.bit_length()+7)//8)
    sz = ct.c_size_t()
    expz(buf,ct.byref(sz),-1,1,0,0,ct.byref(c))
    for z in (a,b,c): clear(ct.byref(z))
    v = int.from_bytes(buf.raw[:sz.value],"little")
    return -v if (x<0)!=(y<0) else v

class Experiment:
    def __init__(self,mu,dual,forced):
        self.mu,self.dual,self.forced = mu,dual,forced
        n = self.n = sum(mu)
        assert n==sum(dual) and len(mu)==3
        self.cells = [(h-j-1,sum(u>j for u in mu[i+1:]))
                      for i,h in enumerate(mu) for j in range(h)]
        self.B = sum(a for a,l in self.cells)
        self.T = sum(l+1 for a,l in self.cells)
        self.bound = 2**n*factorial(n)**2
        self.upper = U = sorted((a,b,n-a-b) for a in range(mu[0],n+1)
                                for b in range(n-a+1)
                                if a>=b>=n-a-b and a+b>=sum(mu[:2]))
        assert U[0]==mu
        lookup = {v:i for i,v in enumerate(U)}
        self.rows = []
        # [s_eta]m_theta and [s_eta]D m_theta by alternant extraction.
        edges = [(0,1),(0,2),(1,2)]
        for idx,theta in enumerate(U):
            M,D = Counter(),Counter()
            for beta in set(permutations(theta)):
                for choices in product(range(2),repeat=3):
                    selected = [edge[c] for edge,c in zip(edges,choices)]
                    eta = tuple(beta[i]+selected.count(i)-(2-i) for i in range(3))
                    j = lookup.get(eta)
                    if j is None: continue
                    assert j<=idx
                    sign = (-1)**sum(choices)
                    M[j] += sign
                    for i in range(3):
                        D[j,beta[i],selected.count(i)] += sign
            assert M[idx]==1
            self.rows.append(([(j,v) for j,v in M.items() if v],
                              [(j,e,h,v) for (j,e,h),v in D.items() if v and j<idx]))

    def evaluate(self,q,k):
        mu,dual,n = self.mu,self.dual,self.n
        t = q**k
        qp = [q**i for i in range(n+1)]
        tp = [1,t,t*t]
        eig = lambda v: sum(qp[h]*tp[2-i] for i,h in enumerate(v))
        E = eig(mu)
        # phi extracts P_mu in three variables. phi(D f)=E phi(f).
        phi,pm = [],[]
        for idx,(v,(M,D)) in enumerate(zip(self.upper,self.rows)):
            old = sum(a*phi[j] for j,a in M if j<idx)
            if idx:
                co = Counter()
                for j,e,h,a in D: co[j] += a*qp[e]*tp[h]
                y = (sum(c*phi[j] for j,c in co.items())-E*old)/(E-eig(v))
            else:
                y = Fraction(1)
            phi.append(y)
            pm.append(old+y)

        # A=(1-t)/(1-q) is an actual k-letter alphabet here.
        # Pack y1,y2 exponents as a+(n+1)b, with y3=1. Each final
        # coefficient is < (3*sum(A))**n, so unpacking is carry-free.
        stride = n+1
        L = (n*(t.bit_length()+2)+7)//8+1
        mx = dual[0]+len(dual)-1
        e = [1]
        for j in range(1,mx+1):
            val,rem = divmod(e[-1]*(t-qp[j-1]),qp[j]-1)
            assert rem==0
            e.append(val)
        def ep(h):
            out = bytearray((stride*h+1)*L)
            for b in range(h+1):
                for a in range(h-b+1):
                    i = (a+stride*b)*L
                    out[i:i+L] = (e[a]*e[b]*e[h-a-b]).to_bytes(L,"little")
            return int.from_bytes(out,"little")
        if len(dual)==2:
            a,b = dual
            S = mul(ep(a),ep(b))-mul(ep(a+1),ep(b-1))
        else:
            r,s,h = dual
            assert r==s==h
            A,B,C,D,H = [ep(i) for i in range(r-2,r+3)]
            S = (mul(C,mul(C,C)-mul(B,D))
                 +mul(D,mul(A,D)-mul(B,C))
                 +mul(H,mul(B,B)-mul(A,C)))
        data = S.to_bytes((S.bit_length()+7)//8,"little")
        acc = Fraction(0)
        for (a,b,c),p in zip(self.upper,pm):
            j = (a+stride*b)*L
            acc += p*int.from_bytes(data[j:j+L],"little")
        # From Macdonald Cauchy: [s_lambda]J_mu =
        # c'_mu [P_mu(Y)]s_lambda[Y(1-t)/(1-q)].
        acc *= prod(1-qp[a+1]*t**l for a,l in self.cells)
        assert acc.denominator==1
        return acc.numerator

    def recover(self):
        B,T,bound = self.B,self.T,self.bound
        p = int(sp.nextprime(2*bound+1000))
        nodes,values = [],[]
        for q in range(2,2+(B+2)//2):
            k,t = B,q**B
            while t<=4*bound*q**B:
                k+=1
                t*=q
            y = self.evaluate(q,k)
            row = []
            for i in range(T+1):
                c = y%t
                if 2*c>t: c-=t
                assert abs(c)<=bound*(q**(B+1)-1)//(q-1)
                row.append(c)
                y=(y-c)//t
            assert y==0
            nodes.extend((q,pow(q,-1,p)))
            values.extend(([c%p for c in row],
                           [(-1)**self.n*c*pow(q,-B,p)%p for c in reversed(row)]))
        # Interpolate in q modulo a prime exceeding twice the rigorous
        # individual coefficient bound. Inverse-q rows use reciprocity.
        N = B+1
        xs=nodes[:N]
        mat=values[:N]
        for h in range(1,N):
            for j in range(N-1,h-1,-1):
                inv=pow(xs[j]-xs[j-h],-1,p)
                mat[j]=[(x-y)*inv%p for x,y in zip(mat[j],mat[j-1])]
        coeff=[mat[-1]]
        for j in range(N-2,-1,-1):
            a=xs[j]
            coeff=[[ (x-a*y)%p for x,y in zip(mat[j],coeff[0])]]+[
                [(x-a*y)%p for x,y in zip(coeff[h-1],coeff[h])]
                for h in range(1,len(coeff))]+[coeff[-1]]
        F={(a,i):(v if 2*v<=p else v-p) for a,row in enumerate(coeff)
           for i,v in enumerate(row) if v}
        assert all(abs(v)<=bound and F.get((B-a,T-i))==(-1)**self.n*v
                   for (a,i),v in F.items())
        return F

def strip(H,h):
    W,R=dict(H),{}
    for i in range(max(i for a,i in H),0,-1):
        for (a,j),v in list(W.items()):
            if j!=i or not v: continue
            R[a,i-1]=-v
            del W[a,i]
            W[a+h,i-1]=W.get((a+h,i-1),0)+v
    assert not any(W.values())
    return R

def spec(H,k,power):
    f=[0]*(1+max(a+k*i for a,i in H))
    for (a,i),v in H.items(): f[a+k*i]+=v
    for _ in range(power):
        f=list(accumulate(f))
        assert not f.pop()
    return f

def diffs(xs):
    while xs:
        yield xs[0]
        xs=[y-x for x,y in zip(xs,xs[1:])]

def certify(H,power,start,b):
    top=max(i for a,i in H)
    assert b>=max(a for a,i in H)
    sign=lambda x:(x>0)-(x<0)
    small=Counter()
    for k in range(start,b+1): small.update(map(sign,spec(H,k,power)))
    tail={k:spec(H,k,power) for k in range(b+1,b+power+2)}
    def at(j,k,r):
        f=tail[k]
        d=j*k+r
        return f[d] if d<len(f) else 0
    N=Counter()
    maxval=0
    def add(x):
        nonlocal maxval
        N[sign(x)]+=1
        maxval=max(maxval,x)
    for j in range(top+1):
        for r in range(b+1):
            for x in diffs([at(j,b+1+u,r) for u in range(power)]): add(x)
        rows=[list(diffs([at(j,b+2+u+v,b+1+v) for v in range(power-u)]))
              for u in range(power)]
        for v in range(power):
            for x in diffs([row[v] for row in rows[:power-v]]): add(x)
    print("cutoff, finite signs, Newton signs, max difference:",b,small,N,maxval,flush=True)
    return not(small[-1] or N[-1])

def run(mu,dual,h):
    start=time.monotonic()
    E=Experiment(mu,dual,h)
    F=E.recover()
    print("mu, lambda transpose, upper size, F terms/max, elapsed:",mu,dual,len(E.upper),
          len(F),max(map(abs,F.values())),round(time.monotonic()-start,1),flush=True)
    R=F
    for j in range(1,h+1): R=strip(R,j)
    b,top=map(max,zip(*R))
    print("zero remainders through",h,"R degrees, terms/max:",b,top,len(R),
          max(map(abs,R.values())),flush=True)
    cutoff=24 if mu==(5,5,5) else b
    passed=certify(R,E.n-h,h+1,cutoff)
    if not passed: passed=certify(F,E.n,h+1,E.B)
    print("all-k pass:",passed)
    for k in sorted({h+1,h+2,h+3,cutoff,cutoff+1,37}):
        f=spec(F,k,E.n)
        g=spec(R,k,E.n-h)
        for j in range(1,h+1):
            a=[0]+list(accumulate(g))
            g=[a[min(i+1,len(g))]-a[max(0,i-k+j+1)] for i in range(len(g)+k-j-1)]
        g=[0]*(h*(h+1)//2)+g
        f1=list(f)
        while f1 and not f1[-1]: f1.pop()
        while g and not g[-1]: g.pop()
        assert g==f1
        ds=[d for d,x in enumerate(f) if x]
        d=(E.B+k*E.T-E.n)//2
        print("k, support, ends, center(d,c), gaps, negatives:",k,(ds[0],ds[-1]),
              (f[ds[0]],f[ds[-1]]),(d,f[d]),ds[-1]-ds[0]+1-len(ds),sum(x<0 for x in f))
    return F
'''
path = Path("rectseed_exact_experiment_615.py")
if not path.exists():
    path.write_text(src)
exec(src)
F0=run((5,5,5),(8,7),3)
assert len(F0)==710 and max(map(abs,F0.values()))==3279
F2=run((7,6,5),(6,6,6),2)
```
