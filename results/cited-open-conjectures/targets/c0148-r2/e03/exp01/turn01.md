```python
from pathlib import Path
src = r'''
from itertools import permutations, product
from functools import cache
from collections import Counter
from fractions import Fraction
from math import prod
import numpy as np

def parts(n, cap, length):
    if n == 0:
        yield ()
    elif length:
        for i in range(min(n, cap), (n+length-1)//length-1, -1):
            for tail in parts(n-i, i, length-1):
                yield (i,)+tail

def dom(a,b):
    return sum(a)==sum(b) and all(sum(a[:i]) >= sum(b[:i]) for i in range(1,len(a)+1))

@cache
def cells(a):
    return {(i,j):(v-j-1,sum(x>j for x in a[i+1:]))
            for i,v in enumerate(a) for j in range(v)}

@cache
def strips(a, size):
    return tuple(tuple(x for x in v if x) for v in
                 product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,))))
                 if sum(v)==sum(a)-size)

@cache
def psi(a,b):
    # Macdonald's P-branching weight: b_child/b_parent on R minus C.
    A,B=cells(a),cells(b)
    cols={j for i,j in A.keys()-B.keys()}
    factors=Counter()
    for (i,j),(u,v) in B.items():
        if a[i]!=b[i] and j not in cols:
            w,z=A[i,j]
            for f,m in [((u,v+1),1),((u+1,v),-1),((w,z+1),-1),((w+1,z),1)]:
                factors[f]+=m
    return tuple(sorted((f,m) for f,m in factors.items() if m))

class Plan:
    def __init__(self,h):
        self.h=h
        W=4*h
        self.theta=(W,3*h+1,3*h+1)
        self.mu=(W,W,h-1,h-1)
        self.A=sum(v*(v-1)//2 for v in self.theta)
        self.S=sum((i+1)*v for i,v in enumerate(self.theta))
        self.K=self.A+1
        self.L=1<<((self.S+1)*self.K-1).bit_length()
        self.targets=[a for a in parts(sum(self.mu),W,5) if len(a)>=4]
        self.weights=[()]
        self.nodes=[()]
        self.extract=[]
        weightids={():0}
        @cache
        def node(a,v):
            if a==v: return 0
            if not dom(a,v): return -1
            terms=[]
            for b in strips(a,v[0]):
                child=node(b,v[1:])
                if child<0: continue
                f=psi(a,b)
                if f not in weightids:
                    weightids[f]=len(self.weights)
                    self.weights.append(f)
                terms.append((child,weightids[f]))
            if not terms: return -1
            i=len(self.nodes)
            self.nodes.append(tuple(terms))
            return i
        delta=(4,3,2,1,0)
        perms=[(v,(-1)**sum(v[i]<v[j] for i in range(5) for j in range(i+1,5)))
               for v in permutations(delta)]
        for a in self.targets:
            ac=tuple(W-x for x in reversed(a+(0,)*(5-len(a))))
            E=Counter()
            for v,sg in perms:
                x=[u+d-e for u,d,e in zip(ac,delta,v)]
                if min(x)<0: continue
                key=tuple(sorted((i for i in x if i),reverse=True))
                E[key]+=sg
            out=Counter()
            for key,m in E.items():
                if m:
                    i=node(self.theta,key)
                    if i>=0: out[i]+=m
            self.extract.append([(i,m) for i,m in out.items() if m])
        self.cf=Counter((a,l+1) for a,l in cells(self.theta).values())
        self.exponents={u+self.K*v for f in self.weights for (u,v),m in f}
        self.exponents.update(u+self.K*v for u,v in self.cf)
        print('h, targets, DAG nodes/edges, branch weights, transform length:',
              h,len(self.targets),len(self.nodes),sum(map(len,self.nodes)),len(self.weights),self.L,flush=True)

    def generic_mod(self,p,g):
        K,L=self.K,self.L
        root=pow(g,(p-1)//L,p)
        assert pow(root,L//2,p)==p-1
        # Coset g*<root>: no branching denominator vanishes.
        def geometric(x,step):
            out=np.empty(L,dtype=np.int64)
            for i in range(L):
                out[i]=x
                x=x*step%p
            return out
        factor={}
        for e in self.exponents:
            f=(1-geometric(pow(g,e,p),pow(root,e,p)))%p
            assert np.all(f)
            factor[e]=f
        # Batch inversion for each vector of binomial factors.
        inverse={}
        for e,f in factor.items():
            vals=f.tolist()
            pref=[1]
            for v in vals: pref.append(pref[-1]*v%p)
            iv=pow(pref[-1],-1,p)
            for j in range(L-1,-1,-1):
                t=vals[j]; vals[j]=iv*pref[j]%p; iv=iv*t%p
            inverse[e]=np.array(vals,dtype=np.int64)
        out=np.empty((len(self.targets),L),np.int64)
        bs=min(1024,max(64,6000000//(len(self.nodes)+len(self.weights))))
        for off in range(0,L,bs):
            sl=slice(off,min(off+bs,L))
            one=np.ones(sl.stop-off,np.int64)
            def weight(f):
                v=one
                for (i,j),m in f:
                    u=(factor if m>0 else inverse)[i+K*j][sl]
                    for _ in range(abs(m)): v=v*u%p
                return v
            W=[weight(f) for f in self.weights]
            C=weight(self.cf.items())
            V=[one]
            for terms in self.nodes[1:]:
                acc=np.zeros_like(one)
                for i,w in terms:
                    if not i: acc+=W[w]
                    elif not w: acc+=V[i]
                    else: acc+=V[i]*W[w]%p
                V.append(acc%p)
            for j,E in enumerate(self.extract):
                acc=np.zeros_like(one)
                for i,m in E: acc+=m*V[i]
                out[j,sl]=(acc%p)*C%p
        # Inverse NTT and remove the multiplicative coset shift.
        bits=(L-1).bit_length()
        rev=np.array([int(format(i,'0%db'%bits)[::-1],2) for i in range(L)])
        rinv=pow(root,-1,p)
        scale=geometric(pow(L,-1,p),pow(g,-1,p))
        res=np.empty((len(self.targets),(self.S+1)*K),np.int32)
        for start in range(0,len(self.targets),16):
            B=out[start:start+16,rev].copy(order='C')
            for k in range(1,bits+1):
                width=1<<k
                m=width//2
                t=np.array([pow(rinv,j*(L//width),p) for j in range(m)],np.int64)
                Y=B.reshape(len(B),-1,width)
                a=Y[:,:,:m].copy()
                b=Y[:,:,m:]*t%p
                Y[:,:,:m]=(a+b)%p
                Y[:,:,m:]=(a-b)%p
            B=B*scale%p
            assert not np.any(B[:,res.shape[1]:])
            res[start:start+len(B)]=B[:,:res.shape[1]]
        return res

def normalized(T,coeff):
    h=T.h
    plain,first,diagonal=Counter(),Counter(),Counter()
    for ij,v in coeff:
        j,i=divmod(ij,T.K)
        d=i-h*j
        plain[d]+=v
        first[d]-=j*v               # coefficient of (1-z), t=q^(-h)z
        diagonal[i+j]+=v
    assert not any(plain.values()), 'complement numerator did not vanish'
    # At t=q, P_theta=s_theta. All requested coefficients except theta vanish.
    if not any(first.values()): return {},diagonal
    n=sum(T.mu)
    shift=h*sum((i+1)*v for i,v in enumerate(T.mu))
    exps=Counter({1:-n})
    scalar=Fraction((-1)**n)
    pole=0
    for shape,m in [(T.mu,1),(T.theta,-1)]:
        for a,l in cells(shape).values():
            b=l+1
            e=a-h*b
            if not e:
                pole+=m
                scalar*=Fraction(b)**m
            else:
                if e<0:
                    scalar*=-1
                    shift+=m*e
                exps[abs(e)]+=m
    assert pole==-1
    ds=[d for d,v in first.items() if v]
    lo,hi=min(ds),max(ds)
    arr=[first[d]*scalar.numerator for d in range(lo,hi+1)]
    for k,j in sorted(exps.items()):
        for _ in range(max(j,0)):
            arr=[a-b for a,b in zip(arr+[0]*k,[0]*k+arr)]
    for k,j in sorted(exps.items()):
        for _ in range(max(-j,0)):
            for i in range(k,len(arr)): arr[i]+=arr[i-k]
            assert not any(arr[-k:])
            arr=arr[:-k]
    assert all(v%scalar.denominator==0 for v in arr)
    return {i+lo+shift:v//scalar.denominator for i,v in enumerate(arr) if v},diagonal

def run(h, direct=False):
    from time import monotonic
    T=Plan(h)
    primes=[(998244353,3),(1004535809,3),(469762049,3),(754974721,11),(167772161,3)]
    # From (2.5): at most 10^|theta| signed fillings in five variables,
    # and at most 5! monomial coefficients in one alternant extraction.
    bound=120*10**sum(T.theta)
    rows=[]; mods=[]; M=1; inverses=[]
    for p,g in primes:
        start=monotonic()
        rows.append(T.generic_mod(p,g))
        mods.append(M)
        inverses.append(pow(M,-1,p))
        M*=p
        print('generic coefficients modulo',p,'seconds',round(monotonic()-start,2),flush=True)
        if M>2*bound: break
    assert M>2*bound
    polys={}
    cdiag=Counter({0:1})
    for a,l in cells(T.theta).values():
        old=cdiag.copy()
        for d,v in old.items(): cdiag[d+a+l+1]-=v
    for idx,lam in enumerate(T.targets):
        rs=[x[idx] for x in rows]
        nz=np.flatnonzero(np.logical_or.reduce([x!=0 for x in rs]))
        generic=[]
        for ij in nz.tolist():
            v=0
            for data,(p,g),m,b in zip(rs,primes,mods,inverses):
                v+=m*(((int(data[ij])-v)*b)%p)
            if v>M//2: v-=M
            assert abs(v)<=bound
            generic.append((ij,v))
        P,diag=normalized(T,generic)
        want=cdiag if lam==T.mu else Counter()
        assert {k:v for k,v in diag.items() if v}=={k:v for k,v in want.items() if v}
        polys[lam]=P
    for r in [4,5]:
        L=[P for a,P in polys.items() if len(a)==r]
        pos=[P for P in L if P]
        print('length,total,nonzero,zero,positive entries,negative entries,internal gaps:',
              r,len(L),len(pos),len(L)-len(pos),sum(sum(v>0 for v in P.values()) for P in pos),
              sum(sum(v<0 for v in P.values()) for P in pos),sum(max(P)-min(P)+1-len(P) for P in pos))
    top=[a for a,P in polys.items() if P and not any(b!=a and Q and dom(b,a) for b,Q in polys.items())]
    print('maximal support targets:',top)
    for a in top[:4]:
        P=polys[a]; lo,hi=min(P),max(P)
        print('checkpoint: lambda, degrees, endpoints, midpoint coefficient, value at 1:',
              a,(lo,hi),(P[lo],P[hi]),((lo+hi)//2,P.get((lo+hi)//2,0)),sum(P.values()))
    negative=[(a,d,v) for a,P in polys.items() for d,v in P.items() if v<0]
    print('negative candidates',negative[:5],flush=True)
    return polys
'''
path=Path('wilson_fiverow_complement_experiment.py')
if path.exists():
    assert path.read_text()==src
else:
    with path.open('x') as f: f.write(src)
exec(src)
P2=run(2)
```
