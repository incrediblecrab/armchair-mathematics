```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="wilson14-"))
print("WORK", work, flush=True)
src = r'''
import math, pathlib
from functools import cache
from collections import Counter
import numpy as np
import sympy as sp

ROOT = pathlib.Path(__file__).parent
n = 14
def parts(n, cap):
    if not n:
        yield ()
    for a in range(1, min(n, cap)+1):
        for v in parts(n-a, a):
            yield (a,)+v

P = [sorted(parts(i,i)) for i in range(n+1)]
idx = {v:i for layer in P for i,v in enumerate(layer)}
sources = [v for v in P[n] if v[0]>2 and len(v)>1 and v[1]>1]
priority = [(5,4,3,2),(7,4,3)]
primes = [998244353,1004535809,985661441]
bound = 2**n*math.factorial(n)**2
assert len(sources)==115 and all(sp.isprime(p) and (p-1)%128==0 for p in primes)
assert math.prod(primes)>2*bound

@cache
def cells(v):
    return {(i,j):(a-j,sum(x>=j for x in v[i+1:]))
            for i,a in enumerate(v) for j in range(1,a+1)}
def DB(v):
    return sum(a for a,l in cells(v).values()),sum(l+1 for a,l in cells(v).values())
def grid(v):
    return tuple(1<<d.bit_length() for d in DB(v))
@cache
def vertical(v,r):
    return [u for u in P[sum(v)+r] if len(u)>=len(v)
            and all(a-(v[i] if i<len(v) else 0) in (0,1) for i,a in enumerate(u))]
@cache
def pieri(v,u):
    rows = {i for i,a in enumerate(u) if i>=len(v) or a!=v[i]}
    cols = {u[i] for i in rows}
    c = Counter()
    for (i,j),(a,l) in cells(v).items():
        if i not in rows and j in cols:
            A,L = cells(u)[i,j]
            c[A,L+1]+=1; c[A+1,L]-=1
            c[a,l+1]-=1; c[a+1,l]+=1
    return tuple(sorted((a,b,1 if e>0 else -1)
                        for (a,b),e in c.items() for _ in range(abs(e))))
@cache
def rule(u):
    r = len(u)
    v = tuple(a-1 for a in u if a>1)
    pool = vertical(v,r)
    assert pool[-1]==u and not pieri(v,u)
    lower = [(w,pieri(v,w)) for w in pool[:-1]]
    incoming = [[] for _ in range(idx[u]+1)]
    for j,rho in enumerate(P[sum(v)][:idx[v]+1]):
        for tau in vertical(rho,r):
            incoming[idx[tau]].append(j)
    gathers = []
    for k in range(max(map(len,incoming))):
        dst = [h for h,z in enumerate(incoming) if k<len(z)]
        gathers.append((np.array(dst),np.array([incoming[h][k] for h in dst])))
    return v,lower,gathers

def closure(selected):
    need = {()}
    def add(u):
        if u not in need:
            need.add(u)
            v,lower,_ = rule(u)
            add(v)
            for w,_ in lower: add(w)
    for u in selected: add(u)
    return sorted(need,key=lambda u:(sum(u),idx[u]))

def ifft_axis(F,axis,N,p,g,scale):
    M = np.moveaxis(F,axis,-1)
    bits = N.bit_length()-1
    rev = [int(format(i,'0%db'%bits)[::-1],2) if bits else 0 for i in range(N)]
    V = np.ascontiguousarray(M[...,rev],dtype=np.uint64)
    size=2
    while size<=N:
        h=size//2
        w=pow(g,-((p-1)//size),p)
        z=np.array([pow(w,i,p) for i in range(h)],np.uint64)
        U=V.reshape(-1,N//size,size)
        a=U[:,:,:h].copy()
        b=(U[:,:,h:]*z)%p
        U[:,:,:h]=(a+b)%p
        U[:,:,h:]=(a+p-b)%p
        size*=2
    norm=np.array([pow(N,-1,p)*pow(g,-scale*i,p)%p for i in range(N)],np.uint64)
    return np.moveaxis(V*norm%p,-1,axis)

def filename(u,p):
    return ROOT/('j_'+'_'.join(map(str,u))+'_'+str(p)+'.npy')

def reconstruct(selected,p,Q,T):
    selected=[u for u in selected if not filename(u,p).exists()]
    if not selected: return
    need=closure(selected)
    g=int(sp.primitive_root(p))
    L=max(Q,T); omega=pow(g,(p-1)//L,p)
    roots=[pow(omega,i,p) for i in range(L)]
    out={u:np.empty((idx[u]+1,Q*T),np.uint32) for u in selected}
    for lo in range(0,Q*T,384):
        hi=min(Q*T,lo+384)
        pos=np.arange(lo,hi); iq=pos//T; it=pos%T
        @cache
        def fac(a,b,sgn):
            v=pow(g,a+37*b,p)
            vals=[(1-v*x)%p for x in roots]
            assert 0 not in vals
            if sgn<0: vals=[pow(x,-1,p) for x in vals]
            return np.array(vals,np.uint64)[(a*iq*(L//Q)+b*it*(L//T))%L]
        @cache
        def prod(factors):
            z=np.ones(hi-lo,np.uint64)
            for key in factors: z=z*fac(*key)%p
            return z
        memo={():np.ones((1,hi-lo),np.uint64)}
        for u in need[1:]:
            v,lower,gathers=rule(u)
            R=np.zeros((idx[u]+1,hi-lo),np.uint64)
            for dst,src in gathers: R[dst]+=memo[v][src]
            for i,(w,ff) in enumerate(lower):
                W=memo[w]
                R[:len(W)]+=(p-prod(ff))*W
                if i%12==11: R%=p
            R%=p
            assert np.all(R[-1]==1)
            memo[u]=R
            if u in out:
                c=prod(tuple((a,l+1,1) for a,l in cells(u).values()))
                out[u][:,lo:hi]=R*c%p
        fac.cache_clear(); prod.cache_clear()
    for u,V in out.items():
        D,B=DB(u)
        Z=ifft_axis(V.reshape(len(V),Q,T),1,Q,p,g,1)
        Z=ifft_axis(Z,2,T,p,g,37)
        assert not np.any(Z[:,D+1:,:]) and not np.any(Z[:,:,B+1:])
        np.save(filename(u,p),Z[:,:D+1,:B+1].astype(np.uint32))

def crt(u):
    f=[np.load(filename(u,p)).astype(np.int64) for p in primes]
    p,r,s=primes
    a=(f[0]+p//2)%p-p//2
    if np.array_equal(a%r,f[1]) and np.array_equal(a%s,f[2]): return a
    a+=p*((f[1]-a)*pow(p,-1,r)%r)
    a=(a+(p*r)//2)%(p*r)-(p*r)//2
    if np.array_equal(a%s,f[2]): return a
    z=((f[2]-a%s)*pow(p*r,-1,s)%s).astype(object)
    a=a.astype(object)+z*(p*r)
    M=p*r*s
    a=(a+M//2)%M-M//2
    assert np.max(np.abs(a))<=bound
    return a

def quotient(c,m):
    H,A,E=c.shape
    D,B=A-1,E-1
    v=np.zeros((H,D+B*m+1),object)
    for b in range(E):
        off=(B-b)*m
        v[:,off:off+A]+=c[:,:,b]
    for _ in range(n): np.cumsum(v,axis=1,out=v)
    assert not np.any(v[:,-n:]), ('inexact division',m)
    return v[:,:-n]

def dominates(u,v):
    return all(sum(u[:i])>=sum(v[:i]) for i in range(1,n+1))
def initial():
    Q,T=grid(priority[0])
    assert grid(priority[1])==(Q,T)
    for p in primes: reconstruct(priority,p,Q,T)
    x=sp.Symbol('q')
    for u,m in zip(priority,(1,2)):
        c=crt(u)
        V=quotient(c,m)
        col=np.array([1],object)
        for i,j in cells(u):
            col=np.convolve(col,np.ones(m*(i+1)+j-1,object))
        assert np.array_equal(col,V[0])
        targets=P[n][:len(V)]
        alive=[t for t,row in zip(targets,V) if np.any(row)]
        top=[t for t in alive if not any(w!=t and dominates(w,t) for w in alive)]
        print("PRIORITY",u,"m",m,"D,B",DB(u),"dominated",sum(dominates(u,t) for t in targets),
              "survive",len(alive),"diagonal zero",not np.any(V[-1]),
              "positive",np.count_nonzero(V>0),"negative",np.count_nonzero(V<0),flush=True)
        for t in top:
            print("MAXIMAL",t,sp.factor(sum(int(a)*x**d for d,a in enumerate(V[idx[t]]) if a)),flush=True)
'''
(work/"w14.py").write_text(src)
sys.path.insert(0,str(work))
import w14
print("CRT", w14.primes, "modulus", w14.math.prod(w14.primes), "twice bound", 2*w14.bound, flush=True)
w14.initial()
print("GRIDS", w14.Counter(map(w14.grid,w14.sources)), flush=True)
```
