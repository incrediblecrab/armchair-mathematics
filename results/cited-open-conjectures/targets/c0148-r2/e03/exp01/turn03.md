```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import permutations, product, combinations
from time import monotonic
import numpy as np
import sympy as sp

def parts(n, width, rows):
    if n == 0:
        yield ()
    elif rows:
        for i in range(min(n,width), (n+rows-1)//rows-1, -1):
            for tail in parts(n-i,i,rows-1):
                yield (i,)+tail

def dominates(a,b):
    return sum(a)==sum(b) and all(sum(a[:i])>=sum(b[:i]) for i in range(1,len(a)+1))

@cache
def cells(a):
    return {(i,j):(r-j-1,sum(s>j for s in a[i+1:]))
            for i,r in enumerate(a) for j in range(r)}

@cache
def strips(a,k):
    return tuple(tuple(i for i in b if i) for b in
                 product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,))))
                 if sum(b)==sum(a)-k)

@cache
def psi(a,b):
    A,B=cells(a),cells(b)
    newcols={j for i,j in A.keys()-B.keys()}
    counts=Counter()
    for (i,j),(u,v) in B.items():
        if a[i]!=b[i] and j not in newcols:
            w,z=A[i,j]
            for f,m in [((u,v+1),1),((u+1,v),-1),((w,z+1),-1),((w+1,z),1)]:
                counts[f]+=m
    return tuple(sorted((f,m) for f,m in counts.items() if m))

def nonzero(P):
    return {d:v for d,v in P.items() if v}

def binomial_mul(P,k):
    R=Counter(P)
    for d,v in P.items():
        R[d+k]-=v
    return nonzero(R)

def experiment(h):
    width=4*h
    mu=(width,width,h-1,h-1)
    theta=(width,3*h+1,3*h+1)
    n=sum(mu)
    nm=sum(i*r for i,r in enumerate(mu))
    shift=h*(n+nm)
    targets=[a for a in parts(n,width,5) if len(a)>=4]
    delta=(4,3,2,1,0)
    signed=[(v,(-1)**sum(v[i]<v[j] for i,j in combinations(range(5),2)))
            for v in permutations(delta)]
    K=1+sum(r*(r-1)//2 for r in theta)
    S=sum((i+1)*r for i,r in enumerate(theta))
    N=K*(S+1)
    L=1<<(N-1).bit_length()
    weights=[()]
    wids={():0}
    nodes=[()]
    @cache
    def node(a,v):
        if a==v: return 0
        if not dominates(a,v): return -1
        edges=[]
        for b in strips(a,v[0]):
            child=node(b,v[1:])
            if child<0: continue
            f=psi(a,b)
            if f not in wids:
                wids[f]=len(weights)
                weights.append(f)
            edges.append((child,wids[f]))
        if not edges: return -1
        nodes.append(edges)
        return len(nodes)-1

    extract=[]
    for a in targets:
        ac=tuple(width-v for v in reversed(a+(0,)*(5-len(a))))
        E=Counter()
        for v,sg in signed:
            x=[u+d-e for u,d,e in zip(ac,delta,v)]
            if min(x)>=0:
                E[tuple(sorted(filter(None,x),reverse=True))]+=sg
        R=Counter()
        for key,m in nonzero(E).items():
            idx=node(theta,key)
            if idx>=0: R[idx]+=m
        extract.append(list(nonzero(R).items()))
    cf=Counter((a,l+1) for a,l in cells(theta).values())
    exponents={u+K*v for f in weights for (u,v),m in f}
    exponents.update(u+K*v for u,v in cf)
    print("h, mu, theta, shift, targets, DAG nodes, NTT length:",
          h,mu,theta,shift,len(targets),len(nodes),L,flush=True)

    def generic_mod(p,g):
        root=pow(g,(p-1)//L,p)
        assert pow(root,L//2,p)==p-1
        def geometric(x,step):
            out=np.empty(L,np.int64)
            for i in range(L):
                out[i]=x
                x=x*step%p
            return out
        factor={}
        inverse={}
        for e in exponents:
            f=(1-geometric(pow(g,e,p),pow(root,e,p)))%p
            assert np.all(f)
            factor[e]=f
            vals=f.tolist()
            pref=[1]
            for v in vals: pref.append(pref[-1]*v%p)
            iv=pow(pref[-1],-1,p)
            for j in range(L-1,-1,-1):
                t=vals[j]
                vals[j]=iv*pref[j]%p
                iv=iv*t%p
            inverse[e]=np.array(vals,np.int64)

        out=np.empty((len(targets),L),np.int64)
        bs=min(1024,max(64,4000000//(len(nodes)+len(weights))))
        for off in range(0,L,bs):
            sl=slice(off,min(off+bs,L))
            one=np.ones(sl.stop-off,np.int64)
            def weight(f):
                v=one
                for (i,j),m in f:
                    u=(factor if m>0 else inverse)[i+K*j][sl]
                    for _ in range(abs(m)): v=v*u%p
                return v
            W=[weight(f) for f in weights]
            C=weight(cf.items())
            V=[one]
            for terms in nodes[1:]:
                acc=np.zeros_like(one)
                for i,w in terms:
                    if not i: acc+=W[w]
                    elif not w: acc+=V[i]
                    else: acc+=V[i]*W[w]%p
                V.append(acc%p)
            for j,E in enumerate(extract):
                acc=np.zeros_like(one)
                for i,m in E: acc+=m*V[i]
                out[j,sl]=(acc%p)*C%p
        bits=(L-1).bit_length()
        rev=np.array([int(format(i,'0%db'%bits)[::-1],2) for i in range(L)])
        rinv=pow(root,-1,p)
        tw=[np.array([pow(rinv,j*(L//(2*m)),p) for j in range(m)],np.int64)
            for m in (1<<k for k in range(bits))]
        scale=geometric(pow(L,-1,p),pow(g,-1,p))
        res=np.empty((len(targets),N),np.int32)
        for start in range(0,len(targets),16):
            B=out[start:start+16,rev].copy(order='C')
            for t in tw:
                m=len(t)
                Y=B.reshape(len(B),-1,2*m)
                a=Y[:,:,:m].copy()
                b=Y[:,:,m:]*t%p
                Y[:,:,:m]=(a+b)%p
                Y[:,:,m:]=(a-b)%p
            B=B*scale%p
            assert not np.any(B[:,N:])
            res[start:start+len(B)]=B[:,:N]
        return res

    primes=[(998244353,3),(1004535809,3),(469762049,3),(754974721,11),(167772161,3)]
    # Equation (2.5) bounds one generic monomial coefficient by 10^|theta|
    # in five variables; the alternant has 120 terms.
    bound=120*10**sum(theta)
    M=1
    data=[]
    for p,g in primes:
        start=monotonic()
        data.append((p,M,pow(M,-1,p),generic_mod(p,g)))
        M*=p
        print("generic modulus, seconds:",p,round(monotonic()-start,2),flush=True)
        if M>2*bound: break
    assert M>2*bound

    # t=q^(-h)z. For exponent e=0, (1-z^b)/(1-z) specializes to b.
    pole=0
    qoff=shift
    exps=Counter({1:-n})
    scalar=Fraction((-1)**n)
    for shape,m in [(mu,1),(theta,-1)]:
        for a,l in cells(shape).values():
            b=l+1
            e=a-h*b
            if e==0:
                pole+=m
                scalar*=Fraction(b)**m
            else:
                if e<0:
                    scalar*=-1
                    qoff+=m*e
                exps[abs(e)]+=m
    assert pole==-1
    diag_theta={0:1}
    for a,l in cells(theta).values():
        diag_theta=binomial_mul(diag_theta,a+l+1)
    polys={}
    for ix,lam in enumerate(targets):
        nz=np.flatnonzero(np.logical_or.reduce([R[ix]!=0 for p,m,b,R in data]))
        plain,first,diag=Counter(),Counter(),Counter()
        for ij in nz.tolist():
            v=0
            for p,m,b,R in data:
                v+=m*(((int(R[ix,ij])-v)*b)%p)
            if v>M//2: v-=M
            assert abs(v)<=bound
            j,i=divmod(ij,K)
            d=i-h*j
            plain[d]+=v
            first[d]-=j*v
            diag[i+j]+=v
        assert not nonzero(plain)
        assert nonzero(diag)==(diag_theta if lam==mu else {})
        D=nonzero(first)
        if not D:
            polys[lam]={}
            continue
        lo,hi=min(D),max(D)
        arr=[D.get(d,0)*scalar.numerator for d in range(lo,hi+1)]
        for k,m in sorted(exps.items()):
            for _ in range(max(m,0)):
                arr=[a-b for a,b in zip(arr+[0]*k,[0]*k+arr)]
        for k,m in sorted(exps.items()):
            for _ in range(max(-m,0)):
                for i in range(k,len(arr)): arr[i]+=arr[i-k]
                assert not any(arr[-k:])
                arr=arr[:-k]
        assert all(v%scalar.denominator==0 for v in arr)
        polys[lam]={i+lo+qoff:v//scalar.denominator for i,v in enumerate(arr) if v}

    for r in (4,5):
        row=[P for a,P in polys.items() if len(a)==r]
        live=[P for P in row if P]
        print("rows, targets, nonzero, zero, positive entries, negative entries, internal gaps:",
              r,len(row),len(live),len(row)-len(live),
              sum(sum(v>0 for v in P.values()) for P in live),
              sum(sum(v<0 for v in P.values()) for P in live),
              sum(max(P)-min(P)+1-len(P) for P in live),flush=True)
    live=[a for a,P in polys.items() if P]
    top=[a for a in live if not any(a!=b and dominates(b,a) for b in live)]
    print("maximal support targets:",top)
    print("support equals their dominance ideal:",
          all(bool(P)==any(dominates(b,a) for b in top) for a,P in polys.items()))
    print("endpoint-sum frequencies:",dict(Counter(min(polys[a])+max(polys[a]) for a in live)))
    print("palindromic / both endpoints 1 / total:",
          sum(all(P.get(min(P)+max(P)-d)==v for d,v in P.items()) for P in map(polys.get,live)),
          sum(P[min(P)]==P[max(P)]==1 for P in map(polys.get,live)),len(live))
    neg=[(a,d,v) for a,P in polys.items() for d,v in P.items() if v<0]
    print("negative candidates:",neg[:5],flush=True)

    # Independent principal specialization at (1,q^h,...,q^(4h)),
    # cleared of the common Weyl denominator.
    lhs=Counter()
    for a in live:
        p=a+(0,)*(5-len(a))
        off=h*sum(i*r for i,r in enumerate(p))
        term={d+off:v for d,v in polys[a].items()}
        for i,j in combinations(range(5),2):
            term=binomial_mul(term,h*(p[i]-p[j]+j-i))
        lhs.update(term)
    A=sum(r*(r-1)//2 for r in mu)
    rhs={h*nm+A:1}
    for i,r in enumerate(mu):
        for j in range(r):
            e=h*(5-i)-j
            assert e>0
            R=Counter()
            for u in range(e):
                for d,v in rhs.items(): R[d+u]+=v
            rhs=R
    for i,j in combinations(range(5),2):
        rhs=binomial_mul(rhs,h*(j-i))
    assert nonzero(lhs)==nonzero(rhs)
    print("full principal-specialization identity: exact",flush=True)

    q=sp.Symbol("q")
    cyclo={sp.Poly(sp.cyclotomic_poly(i,q),q,domain=sp.ZZ):i
           for i in range(1,2*width+11)}
    for a in top:
        P=polys[a]
        lo,hi=min(P),max(P)
        poly=sp.Poly.from_dict({(d-lo,):v for d,v in P.items()},q,domain=sp.ZZ)
        unit,factors=sp.factor_list(poly)
        print("checkpoint lambda, support, endpoints, midpoint (d,coeff), value at 1:",
              a,(lo,hi),(P[lo],P[hi]),((lo+hi)//2,P.get((lo+hi)//2,0)),sum(P.values()))
        print("after removing lowest q-power: unit, (cyclotomic index or factor, multiplicity):",
              unit,[(cyclo.get(f,f.as_expr()),m) for f,m in factors],flush=True)
    return not neg

if experiment(2):
    experiment(3)
```
