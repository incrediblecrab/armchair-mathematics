```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import gcd, prod, isqrt, lcm
from fractions import Fraction as F
from collections import Counter
import numpy as np
from sympy import factorint, primerange

# Recheck all twenty curves from turn 5 and try the highest marginal
# coverage representatives from turn 6 with a stronger Mordell-Weil sieve.
old="""012346 012357 012467 013457 012468 012469 012568 013589
014568 012359 012579 012489 012368 012458 015679 023458 024569 013569
012379 023469""".split()
top=[
(0,1,2,3,6,7),(0,2,4,5,8,12),(0,1,2,3,8,10),(0,1,3,5,6,8),
(0,1,3,4,5,7),(0,1,5,6,8,10),(0,2,3,5,8,10),(0,2,3,4,7,10),
(0,1,3,7,9,12),(0,1,2,3,7,11),(0,1,4,7,10,12),(0,2,3,4,9,12),
(0,1,2,4,7,8),(0,2,3,5,9,12),(0,1,3,4,10,13),(0,3,4,5,7,10),
(0,1,6,7,8,12),(0,2,5,6,11,14),(0,1,2,5,6,8),(0,1,5,7,9,11),
(0,2,5,6,9,12),(0,1,2,4,8,9),(0,1,2,5,7,9),(0,1,3,5,8,9),
(0,1,2,3,5,8),(0,1,3,4,6,8),(0,1,2,5,8,9),(0,1,2,3,5,10),
(0,3,5,6,8,12),(0,1,4,5,6,14),(0,1,2,3,7,9),(0,1,3,4,8,9),
(0,2,3,4,7,9),(0,1,2,6,10,14)]
targets=list(dict.fromkeys(top+[tuple(map(int,t)) for t in old]))

@lru_cache(None)
def fac(a): return dict((int(p),int(n)) for p,n in factorint(abs(a)).items())
def insert(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]
def sc(z,p):
    if not p: return int(z<0)
    v=0
    while z%p==0: z//=p; v^=1
    if p==2: return v | (((z-1)//2%2)<<1) | (((z*z-1)//8%2)<<2)
    return v | (int(pow(z%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1
def descent(H):
    fs=list(map(fac,H[1:]))
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    E=[-c//h for h in H[1:]]
    S=sorted({2}.union(*(fac(e-f) for e,f in combinations(E,2))))
    G=[-1]+S; rows={}; dim2={}
    for p in [0]+S:
        B={}; dim=2 if not p else 6 if p==2 else 4
        def add(V): insert(B,sum(v<<(3*i) for i,v in enumerate(V)))
        for i,e in enumerate(E):
            V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
            V[i]=reduce(xor,V); add(V)
        if p and len(B)<dim:
            depth=max(fac(e-f).get(p,0) for e,f in combinations(E,2))
            def candidates():
                yield from range(-12,33)
                for k in range(depth+4):
                    for e in E:
                        for u in range(1,max(9,2*p+1)):
                            if u%p:
                                yield e+p**k*u
                                yield e-p**k*u
            seen=set(E)
            for x in candidates():
                if x in seen: continue
                seen.add(x)
                V=[sc(x-e,p) for e in E]
                if not reduce(xor,V): add(V)
                if len(B)==dim: break
        assert len(B)<=dim
        A=[sc(g,p) for g in G]
        for b in B.values():
            V=[(b>>(3*j))&7 for j in range(5)]
            insert(rows,sum(hil(a,V[j]^V[-1],p)<<(j*len(G)+i)
                            for j in range(4) for i,a in enumerate(A)))
    # Dimension of <P, J[2]> modulo 2 in J(Q), not just locally.
    for e in E+[0]:
        V=[e-f for f in E]
        if 0 in V: V[V.index(0)]=prod(t for t in V if t)
        def bits(z):
            fs=fac(z); assert set(fs)<=set(S)
            return int(z<0)+sum((fs.get(p,0)%2)<<(1+j) for j,p in enumerate(S))
        insert(dim2,sum(bits(z)<<(i*len(G)) for i,z in enumerate(V[:4])))
    ub=4*len(G)-len(rows)-4
    assert 0<=ub and len(dim2)<=4+ub
    return ub,len(dim2)

def trim(a):
    while a and not a[-1]: a.pop()
    return tuple(a)
class Jac:
    O=((1,),())
    def __init__(self,H,p):
        self.p=p; self.H=H
        f=(1,)
        for h in H[1:]: f=self.mul(f,(1,h%p))
        self.f=f
        self.P=((0,1),(1,))
        roots=[-pow(h,-1,p)%p for h in H[1:]]
        self.T=[self.O]
        for e in roots[:4]:
            t=((-e%p,1),())
            self.T += [self.add(t,s) for s in self.T]
        assert len(set(self.T))==16
        chi=[0]+[1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(1,p)]
        nu=chi.index(-1)
        n1=1; self.points=[(None,self.O)]
        ys={i:[] for i in range(p)}
        for y in range(p): ys[y*y%p].append(y)
        for x in range(p):
            z=prod(1+h*x for h in H[1:])%p
            for y in ys[z]:
                self.points.append((x,((-x%p,1),(y,) if y else ())))
                n1+=1
        n2=p*p+1+sum(chi[prod((1+h*a)**2-nu*(h*b)**2 for h in H[1:])%p]
                      for a in range(p) for b in range(p))
        self.N=(n1*n1+n2)//2-p
        assert (n1*n1+n2)%2==0 and self.N%16==0
        self.exp=self.N//8
        self.ord=self.exp
        assert self.times(self.ord,self.P)==self.O
        for ell in fac(self.exp):
            while self.ord%ell==0 and self.times(self.ord//ell,self.P)==self.O:
                self.ord//=ell
    def plus(self,a,b,s=1):
        p=self.p
        return trim([((a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0))%p
                     for i in range(max(len(a),len(b)))])
    def mul(self,a,b):
        if not a or not b: return ()
        p=self.p; t=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): t[i+j]+=u*v
        return trim([x%p for x in t])
    def div(self,a,b):
        assert b
        p=self.p; a=list(a); s=pow(b[-1],-1,p)
        q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            k=len(a)-len(b); v=a[-1]*s%p; q[k]=v
            for j,u in enumerate(b): a[j+k]=(a[j+k]-v*u)%p
            while a and not a[-1]: a.pop()
        return tuple(q),tuple(a)
    def exact(self,a,b):
        q,r=self.div(a,b); assert not r; return q
    def eg(self,a,b):
        s,t=(1,),(); u,v=(),(1,)
        while b:
            q,r=self.div(a,b); a,b=b,r
            s,t=t,self.plus(s,self.mul(q,t),-1)
            u,v=v,self.plus(u,self.mul(q,v),-1)
        k=(pow(a[-1],-1,self.p),)
        return tuple(self.mul(z,k) for z in (a,s,u))
    def add(self,D,E):
        if D==self.O: return E
        if E==self.O: return D
        a,b=D; c,d=E
        g,s,t=self.eg(a,c)
        if g==(1,): w=(); h=g
        else:
            h,k,w=self.eg(g,self.plus(b,d))
            s=self.mul(s,k); t=self.mul(t,k)
        u=self.exact(self.mul(a,c),self.mul(h,h))
        if u==(1,): return self.O
        v=self.plus(self.mul(self.mul(s,a),d),self.mul(self.mul(t,c),b))
        if w: v=self.plus(v,self.mul(w,self.plus(self.mul(b,d),self.f)))
        v=self.div(self.exact(v,h),u)[1]
        while len(u)>3:
            u=self.exact(self.plus(self.f,self.mul(v,v),-1),u)
            u=self.mul(u,(pow(u[-1],-1,self.p),))
            v=self.div(self.plus((),v,-1),u)[1]
        return u,v
    def times(self,n,D):
        out=self.O
        while n:
            if n&1: out=self.add(out,D)
            n//=2
            if n: D=self.add(D,D)
        return out

def logdir(J):
    H,p,n=J.H,J.p,J.ord
    assert n>=5
    M=p*p
    e1,e2=[-pow(h,-1,M)%M for h in H[1:3]]
    f=[1]
    for h in H[1:]:
        f=[(a+h*b)%M for a,b in zip(f+[0],[0]+f)]
    y=[1]
    for i in range(1,n):
        y.append(((f[i] if i<len(f) else 0)-sum(y[j]*y[i-j] for j in range(1,i)))*pow(2,-1,M)%M)
    nu=(n+4)//2-1; nv=(n-1)//2+1
    assert nu+nv==n+1
    A=np.zeros((n,n+1),dtype=np.int64)
    for j in range(nu):
        for k,z in enumerate((e1*e2,-e1-e2,1)):
            if j+k<n: A[j+k,j]=z%M
    for j in range(nv): A[j:,nu+j]=y[:n-j]
    original=A.copy(); piv=[]; row=0
    for j in range(n+1):
        if row==n: break
        ids=np.flatnonzero(A[row:,j]%p)
        if not len(ids): continue
        i=row+int(ids[0]); A[[i,row]]=A[[row,i]]
        A[row]=A[row]*pow(int(A[row,j]),-1,M)%M
        A[row+1:]=(A[row+1:]-A[row+1:,j,None]*A[row])%M
        piv.append(j); row+=1
    assert row==n
    free,=set(range(n+1))-set(piv)
    v=np.zeros(n+1,dtype=np.int64); v[free]=1
    for i in range(n-1,-1,-1): v[piv[i]]=-int(A[i]@v)%M
    assert np.all(original@v%M==0)
    def ev(C,e): return sum(int(a)*pow(e,i,M) for i,a in enumerate(C))%M
    u=w=0
    for e,o in ((e1,e2),(e2,e1)):
        z=ev(v[nu:],e); der=(e-o)*ev(v[:nu],e)%p
        assert z%p==0 and der
        t=z//p*pow(der,-1,p)%p
        u+=t; w+=e*t
    return u%p,w%p

def known(H,B=170):
    pts={None,F(0)}|{-F(1,h) for h in H[1:]}
    for b in range(1,B+1):
        for a in range(-B,B+1):
            if gcd(a,b)!=1: continue
            z=b*prod(b+a*h for h in H[1:])
            if z>=0 and isqrt(z)**2==z: pts.add(F(a,b))
    return pts
def red(x,p):
    if x is None or x.denominator%p==0: return None
    return x.numerator*pow(x.denominator,-1,p)%p

def run(H,ub,d2):
    pts=known(H)
    Js=[Jac(H,p) for p in primerange(5,44)
        if len(set(h%p for h in H))==6]
    M=16 if d2==4+ub else 1
    for ell in (3,5,7):
        notors=any(J.p!=ell and J.N%ell for J in Js)
        primitive=any(J.exp%ell==0 and J.ord>(0) and (J.exp//ell)%J.ord!=0 for J in Js)
        if notors and (ub==0 or primitive): M*=ell
    # For every prime factor of M, <P,J[2]> surjects modulo that prime.
    # Thus every global point is jP+t modulo MJ(Q), 0<=j<M, t in J[2].
    rem=np.ones((16,M),dtype=bool)
    trace=[]
    for J in Js:
        p=J.p
        h=J.exp//gcd(M,J.exp)
        u,w=logdir(J) if ub else (0,0)
        knownred={red(x,p) for x in pts}
        unsafe=set()
        for x,D in J.points:
            nonvanish=not ub or (u if x is None else w-u*x)%p
            if x not in knownred or not nonvanish:
                unsafe.add(J.times(h,D))
        # If a class projects to no disk or only to disks containing a
        # known point where Chabauty gives uniqueness, it is settled.
        P=J.times(h,J.P)
        cyc=[J.O]
        while True:
            d=J.add(cyc[-1],P)
            if d==J.O: break
            cyc.append(d)
            assert len(cyc)<=M
        assert M%len(cyc)==0
        for it,t in enumerate(J.T):
            if not np.any(rem[it]): continue
            t=t if h%2 else J.O
            row=[J.add(t,d) in unsafe for d in cyc]
            rem[it]&=np.tile(row,M//len(cyc))
        trace.append((p,int(rem.sum())))
        if not rem.any(): break
    extra=sorted(1/x for x in pts if x is not None and x and all(x!=-F(1,h) for h in H[1:]))
    return M,trace,tuple(map(str,extra))

stats=Counter(); certificates={}
for H in targets:
    ub,d2=descent(H)
    if ub>1:
        stats["rank bound >1"]+=1
        print(H,"skip, rank bound",ub,flush=True)
        continue
    M,trace,extra=run(H,ub,d2)
    done=trace[-1][1]==0
    stats["complete" if done else "incomplete"]+=1
    if done: certificates[H]=extra
    print(H,"rank<=",ub,"sieve modulus",M,"remaining by prime",trace,
          "known nonbranch T",extra,flush=True)
print("Totals:",dict(stats))
print("Complete lists (also include six branches and sextic infinities):",certificates)
```
