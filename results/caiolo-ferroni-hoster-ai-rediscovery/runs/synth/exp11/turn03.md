```python
from math import comb, prod
from functools import lru_cache
from time import monotonic

start = monotonic()

@lru_cache(None)
def clique(s,u):
    R = [[1]]
    for a in range(1,s+1):
        v = R[-1]+[0]
        R.append([(k+u)*v[k]+(v[k-1] if k else 0) for k in range(a+1)])
    C = {}
    for a in range(s+1):
        C[a,0] = [(k,0,c) for k,c in enumerate(R[a][:-1]) if c]
        if a>=2:
            row = []
            for k in range(a):
                bad = R[a-2][k-1] if k else 0
                miss = R[a-2][k-2] if k>=2 else 0
                c = R[a][k]-bad-miss
                if c: row.append((k,0,c))
                if miss: row.append((k,1,miss))
            C[a,1] = row
    return C

def pack(cs,W):
    z=0
    for v in reversed(cs):
        z=(z<<W)+v
    return z

class Engine:
    def __init__(self,s,b):
        self.s,self.b=s,b
        n=s+b
        self.size=((n+1)*((1+n*150+comb(s,2)).bit_length()+3)+64+7)//8
        self.W=self.size*8
        self.mid=1<<(self.W-1)
        self.off=[pack([self.mid]*(i+1),self.W) for i in range(n+2)]
        Z,self.LZ=self.solve(1,1,0,None,True)
        J=clique(s,0)
        f={key:[-Z[key][l]-sum(c*Z[k,m][l] for k,m,c in J[key])
                for l in range(b+1)] for key in J}
        diff,_=self.solve(0,0,1,f,False)
        self.delta=diff[s,1][b]

    def digits(self,v,r):
        z=(v+self.off[r]).to_bytes((r+1)*self.size,'little')
        return [int.from_bytes(z[i:i+self.size],'little')-self.mid
                for i in range(0,len(z),self.size)]

    def reflect(self,A,r):
        if not r: return 1
        z=self.digits(A,r)
        c,h=0,[]
        for i in range((r+1)//2):
            c+=z[r-i]-z[i]
            h.append(c)
        return pack(h+(h[-2::-1] if r%2 else h[::-1]),self.W)

    def solve(self,u,w,extra,force,keep):
        C=clique(self.s,u)
        D=[[(l,comb(B,l)*w**(B-l)) for l in range(B)] if w else []
           for B in range(self.b+1)]
        vals,zeta,wide={},{},{}
        for key,cr in C.items():
            a,m=key
            sources=[(wide[k,e],c) for k,e,c in cr]
            row,dw,zw=[],[],[]
            for B in range(self.b+1):
                inside=sum(c*row[l] for l,c in D[B])
                A=inside+sum(c*v[B] for v,c in sources)
                P=self.reflect(A+(force[key][B] if force else 0),a+B+extra)
                row.append(P)
                dw.append(P+inside)
                if keep: zw.append(P+A)
            vals[key],wide[key]=row,dw
            if keep: zeta[key]=zw
        return vals,zeta

    def H(self,p,q):
        s,b=self.s,self.b
        T,_=self.solve(p+1,q+1,1,self.LZ,False)
        h=self.digits((-1)**(s+b+1)*(T[s,1][b]+self.delta),s+b)
        def mc(u): return prod(range(u,u+s))-prod(range(u,u+s-1))
        assert h==h[::-1] and h[0]==mc(p+1)*(q+1)**b-mc(1)
        return h

def gamma(h):
    d=len(h)-1
    g=[]
    for k in range(1+d//2):
        g.append(h[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(g)))
    return g

def differences(vs):
    ds=[]
    while vs:
        ds.append(vs[0])
        vs=[[y-x for x,y in zip(a,b)] for a,b in zip(vs,vs[1:])]
    return ds

def table(E):
    # Every transition preserving v uses p+1 and q+1 at most once per
    # consumed leaf; all other transitions are independent of p and q.
    # Thus degree <= (s,b), and these differences suffice identically.
    s,b=E.s,E.b
    qrows=[differences([gamma(E.H(p,q)) for q in range(1,b+2)])
           for p in range(1,s+2)]
    T={}
    for j in range(b+1):
        for i,f in enumerate(differences([row[j] for row in qrows])):
            T[i,j]=f
    P,Q=109,113
    ref=gamma(E.H(P,Q))
    weights=[(comb(P-1,i)*comb(Q-1,j),f) for (i,j),f in T.items()]
    assert all(c==sum(w*f[k] for w,f in weights) for k,c in enumerate(ref))
    return T

def sign_at(f,m,k):
    # sign of gamma(-m*2^k)
    if k>=0:
        t=-(m<<k)
        v=0
        for c in reversed(f): v=v*t+c
    else:
        v,sh=f[-1],0
        for c in reversed(f[:-1]):
            sh-=k
            v=-m*v+(c<<sh)
    return (v>0)-(v<0)

def separators(T,bits):
    # Signs of every forward difference, not just of the sampled polynomials.
    ks=list(T)
    order=list(dict.fromkeys([ks[0],ks[-1],ks[len(ks)//2]]+ks))
    fs=[T[k] for k in order]
    d=len(fs[0])-1
    assert all(f[0]>0 and f[-1]>0 for f in fs)
    need=-1
    pts=[]
    for j in range(-95,11):
        for m in range(1<<bits,2<<bits):
            k=j-bits
            if sign_at(fs[0],m,k)!=need: continue
            if any(sign_at(f,m,k)!=need for f in fs[1:]): continue
            pts.append((m,k))
            need=-need
            if len(pts)==d-1:
                return pts
    return pts

def main():
    for s in (3,72):
        b=73-s
        T=table(Engine(s,b))
        print("s,b",s,b,"Newton polynomials",len(T),
              "degrees",sorted({len(f)-1 for f in T.values()}),
              "positive constants and leading terms",all(f[0]>0 and f[-1]>0 for f in T.values()),
              "grid seconds",round(monotonic()-start,1),flush=True)
        for bits in (4,7):
            pts=separators(T,bits)
            print("s",s,"mesh bits",bits,"common interior alternating signs",len(pts),
                  "of 35","seconds",round(monotonic()-start,1),flush=True)
            if len(pts)==35:
                print("ALL POSITIVE INTEGER p,q CERTIFIED; gamma points -m*2^k:",pts,flush=True)
                break
        clique.cache_clear()
main()
```
