```python
from itertools import combinations
from functools import lru_cache
from math import prod, isqrt
from collections import Counter
from base64 import b85decode
from zlib import decompress
from sympy import primerange
from time import monotonic

start=monotonic()
pairs=[t for t in combinations(range(2,51),2) if sum(t)<=52]
bounds=dict(zip(pairs,decompress(b85decode(b"""c-lQu2@=FG2wKGK|DRkylbJR(9-vqjs#tpAqiMUUeb50QF%piT^zlu1Y{ukIq2ox64JTpza>2=lDm0K<;-t_}bcLS7&<WC|TxM|G8w{15xCSc}g$LNZ{S&wO?O-RK8H+m}Gg>1Fbyk7&jmO){pn?A!zJVAO&|^*;HxP0iT~9GzS}LSG*x^QJo|)-_#<He;*`}#Y5^yvmI}6maQm+<FA+myWsF*5teX9*-AzoMZ){mTmH&Jt2jg;wmM$<17R4;60X8k_+0R<f""")),strict=True))
pr=tuple(map(int,primerange(3,180)))
def leg(x,p):
    z=pow(x%p,(p-1)//2,p)
    return z if z<=1 else -1

def admissible(S,p):
    ds=[]
    branches=[]
    for x in range(p):
        zz={leg(x+s,p) for s in S}-{0}
        if len(zz)>1: continue
        if any((x+s)%p==0 for s in S):
            branches.append(next(s for s in S if not (x+s)%p))
        else:
            ds.append(x)
    return branches,ds

class BadChart(Exception): pass
# Polynomial arithmetic in (Z/p^2)[X], low coefficient first.
def norm(t):
    t=list(t)
    while t and not t[-1]: t.pop()
    return tuple(t)
def plus(a,b,sg=1):
    return norm(((a[k] if k<len(a) else 0)+sg*(b[k] if k<len(b) else 0))%M
                for k in range(max(len(a),len(b))))
def scale(a,k): return norm((t*k)%M for t in a)
def mult(a,b):
    if not a or not b: return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return norm(z%M for z in c)
def inv(a):
    if not a%P: raise BadChart()
    return pow(a,-1,M)
def divrem(a,b):
    ki=inv(b[-1])
    q=[0]*max(0,len(a)-len(b)+1)
    a=list(a)
    for k in reversed(range(len(q))):
        q[k]=a[k+len(b)-1]*ki%M
        for j in range(len(b)): a[k+j]=(a[k+j]-q[k]*b[j])%M
    return norm(q),norm(a)
def mod(a,b): return divrem(a,b)[1]
def exact(a,b):
    q,r=divrem(a,b)
    assert not r
    return q
def invert_mod(a,b):
    x,y=b,mod(a,b)
    u,v=(),(1,)
    while y:
        q,r=divrem(x,y)
        x,y=y,r
        u,v=v,plus(u,mult(q,v),-1)
    if len(x)!=1: raise BadChart()
    return mod(scale(u,inv(x[0])),b)
def red(u,v):
    while len(u)>3:
        u=exact(plus(f,mult(v,v),-1),u)
        u=scale(u,inv(u[-1]))
        v=mod(scale(v,-1),u)
    return u,v
def twice(D):
    u,v=D
    z=exact(plus(f,mult(v,v),-1),u)
    t=mod(mult(z,invert_mod(scale(v,2),u)),u)
    return red(mult(u,u),plus(v,mult(u,t)))
def step(D):
    u,v=D
    ui=inv(u[0])
    t=(y0-(v[0] if v else 0))*ui%M
    return red((0,)+u,plus(v,scale(u,t)))
def init():
    global M,P,f,y0
def prepare(r,C,p):
    global M,P,f,y0
    M=p*p; P=p
    f=(1,)
    for z in r: f=mult(f,((-z)%M,1))
    # sqrt(prod(C/s)) = C^2.
    y0=C*C%M
    assert y0*y0%M==f[0]
    v=[y0]
    for k in (1,2):
        v.append((f[k]-sum(v[j]*v[k-j] for j in range(1,k)))*inv(2*y0)%M)
    pre={k:red((0,)*k+(1,),norm(v[:k])) for k in (1,2,3)}
    @lru_cache(None)
    def mul(n):
        if n in pre: return pre[n]
        D=twice(mul(n//2))
        return step(D) if n%2 else D
    return mul

def jac_order(S,p):
    # Work on the sextic, with two rational infinities. For F_p^2 use
    # chi_p(Norm(z+s)), with conjugate pairs sharing the count.
    L=[leg(k,p) for k in range(p)]
    eta=next(k for k in range(2,p) if L[k]==-1)
    vv=[[((a+s)*(a+s))%p for s in S] for a in range(p)]
    n1=p+2+sum(prod(L[(x+s)%p] for s in S) for x in range(p))
    charsum=p-6
    for b in range(1,(p+1)//2):
        h=eta*b*b%p
        charsum+=2*sum(prod(L[z-h] for z in row) for row in vv)
    n2=p*p+2+charsum
    return (n1*n1+n2)//2-p

def direction(S,p):
    C=prod(S[1:])
    r=tuple(-C//s for s in S[1:])
    N=jac_order(S,p)
    mul=prepare(r,C,p)
    for a in [3,4,5,7,9,11,13,17,19]+[N//2-k for k in range(1,36)]:
        if not 0<a<N: continue
        try:
            u,v=mul(a)
            uu,vv=mul(N-a)
            if len(u)!=3 or len(uu)!=3: continue
            assert not any((x-y)%p for x,y in zip(u,uu))
            if (u[1]*u[1]-4*u[0])%p==0: continue
            assert not any(z%p for z in plus(v,vv))
            delta=norm(((x-y)//p)%p for x,y in zip(u,uu))
            z=mod(mult(delta,invert_mod(scale(v,2),u)),u)
            xz=mod((0,)+z,u)
            L0=(z[1] if len(z)>1 else 0)%p
            L1=(xz[1] if len(xz)>1 else 0)%p
            # The traces of delta/(2v u') and X*delta/(2v u') are
            # coefficients of X in the respective remainders modulo u.
            if not (L0 or L1): return None
            return N,a,L0,L1
        except BadChart:
            continue
    return None

prio=[(12,23),(5,46),(5,24)]
solved={}
miss={}
for ij in prio+[t for t in pairs if bounds[t]<=1 and t not in prio]:
    S=(0,1,*ij,51,52)
    C=prod(S[1:])
    attempted=0
    for p in pr:
        if len({s%p for s in S})!=6: continue
        branches,ds=admissible(S,p)
        if ds: continue
        attempted+=1
        if bounds[ij]==0:
            # At good odd p the reduction kernel is torsion-free; any
            # two rational points in one disk thus have the same class,
            # hence are equal, when J(Q) has rank zero.
            solved[ij]=(p,"rank zero",branches)
            break
        w=direction(S,p)
        if not w: continue
        N,a,L0,L1=w
        if L1==0: continue  # Both original infinities map to X=0.
        if any((L0%p==0 if s==0 else (s*L1+C*L0)%p==0) for s in branches):
            continue
        solved[ij]=(p,N,a,(L0,L1),tuple(branches))
        break
    if ij not in solved: miss[ij]=attempted
    if ij in prio:
        print("Priority pair",ij,"complete exclusion certificate",solved.get(ij),
              "eligible primes tested",attempted,flush=True)
print("Certified pairs up to reflection:",len(solved),"by prime",dict(Counter(v[0] for v in solved.values())))
print("Certificate tuple is p,#J(Fp),a,log(#J*P0)/p direction,admissible finite branch labels")
for t,w in sorted(solved.items()): print(t,w)
print("Unresolved among rank <=1, by number of eligible primes tried:",dict(Counter(miss.values())))
print("Seconds",round(monotonic()-start,2))
```
