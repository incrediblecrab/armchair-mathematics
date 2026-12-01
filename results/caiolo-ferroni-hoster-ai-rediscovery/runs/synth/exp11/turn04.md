```python
from math import comb, prod
from functools import lru_cache
from time import monotonic

start = monotonic()

def pack(cs, W):
    v = 0
    for c in reversed(cs):
        v = (v << W) + c
    return v

@lru_cache(None)
def clique(s, u):
    R = [[1]]
    for a in range(1, s+1):
        v = R[-1]+[0]
        R.append([(k+u)*v[k]+(v[k-1] if k else 0) for k in range(a+1)])
    C = {}
    for a in range(s+1):
        C[a,0] = [(k,0,v) for k,v in enumerate(R[a][:-1]) if v]
        if a >= 2:
            row = []
            for k in range(a):
                bad = R[a-2][k-1] if k else 0
                miss = R[a-2][k-2] if k >= 2 else 0
                good = R[a][k]-bad-miss
                if good: row.append((k,0,good))
                if miss: row.append((k,1,miss))
            C[a,1] = row
    return C

class Engine:
    def __init__(self,s,b):
        self.s,self.b,self.n = s,b,s+b
        n = s+b
        self.size = ((n+1)*((1+n*150+comb(s,2)).bit_length()+4)+64+7)//8
        self.W = 8*self.size
        self.mid = 1<<(self.W-1)
        self.bias = [pack([self.mid]*(i+1),self.W) for i in range(n+2)]
        self.keys = list(clique(s,0))
        self.bin = [[comb(i,j) for j in range(i+1)] for i in range(b+1)]
        Z,LZ = self.solve(1,1,0,None,True)
        J = clique(s,0)
        f = {key:[-Z[key][l]-sum(c*Z[k,m][l] for k,m,c in J[key])
                  for l in range(b+1)] for key in J}
        diff,_ = self.solve(0,0,1,f,False)
        self.delta = diff[s,1][b]
        self.LZ = LZ
        self.R = {key:[self.reflect(v,key[0]+l+1) for l,v in enumerate(row)]
                  for key,row in LZ.items()}

    def digits(self,v,d):
        z = (v+self.bias[d]).to_bytes((d+1)*self.size,'little')
        return [int.from_bytes(z[i:i+self.size],'little')-self.mid
                for i in range(0,len(z),self.size)]

    def reflect(self,A,r):
        if not r: return 1
        z = self.digits(A,r)
        c,h = 0,[]
        for i in range((r+1)//2):
            c += z[r-i]-z[i]
            h.append(c)
        return pack(h+(h[-2::-1] if r%2 else h[::-1]),self.W)

    def solve(self,u,w,extra,force,keep):
        C = clique(self.s,u)
        D = [[(l,c*w**(B-l)) for l,c in enumerate(row[:-1])] if w else []
             for B,row in enumerate(self.bin)]
        vals,zeta,wide = {},{},{}
        for key,cr in C.items():
            a,m = key
            sources = [(wide[k,e],c) for k,e,c in cr]
            row,dw,zw = [],[],[]
            for B in range(self.b+1):
                inside = sum(c*row[l] for l,c in D[B])
                A = inside+sum(c*v[B] for v,c in sources)
                P = self.reflect(A+(force[key][B] if force else 0),a+B+extra)
                row.append(P)
                dw.append(P+inside)
                if keep: zw.append(P+A)
            vals[key],wide[key] = row,dw
            if keep: zeta[key] = zw
        return vals,zeta

    def wpowers(self,p):
        # Forward substitution for the initial row of the inverse kernel
        # N_ij [d+1]_x, on v-free states with v=0 available in the contraction.
        # Along such a chain w=q+1 telescopes to w^(initial-final isolate count).
        s,b,n = self.s,self.b,self.n
        inc = {key:[] for key in self.keys}
        for key,row in clique(s,p+1).items():
            for a,m,c in row: inc[a,m].append((key,c))
        coeff = [0]*(b+1)
        wide = {}
        for key in reversed(self.keys):
            a,m = key
            sources = [(wide[k],c) for k,c in inc[key]]
            row,dw = [0]*(b+1),[0]*(b+1)
            for l in reversed(range(b+1)):
                d = n-a-l
                inside = sum(self.bin[j][l]*row[j] for j in range(l+1,b+1))
                A = inside+sum(c*v[l] for v,c in sources)
                h = self.reflect(A,d+1) if d else int(key==(s,1))
                row[l],dw[l] = h,h+inside
                coeff[b-l] += h*self.R[key][l]
            wide[key] = dw
        coeff[0] += self.delta
        if not n%2: coeff = [-v for v in coeff]
        return coeff

    def standard(self,p,q):
        T,_ = self.solve(p+1,q+1,1,self.LZ,False)
        z = T[self.s,1][self.b]+self.delta
        return z if self.n%2 else -z

def gamma(h):
    d=len(h)-1
    g=[]
    for k in range(1+d//2):
        g.append(h[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(g)))
    return g

def diffs(rows):
    out=[]
    while rows:
        out.append(rows[0])
        rows=[[y-x for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    return out

def newton(E):
    s,b,n=E.s,E.b,E.n
    qmat=[]
    for e in range(b+1):
        v=[(q+1)**e for q in range(1,e+2)]
        row=[]
        while v:
            row.append(v[0])
            v=[y-x for x,y in zip(v,v[1:])]
        qmat.append(row)
    qrows=[]
    for p in range(1,s+2):
        powers=E.wpowers(p)
        if p in (1,4,s+1):
            q=31
            assert sum(v*(q+1)**e for e,v in enumerate(powers))==E.standard(p,q)
        qrows.append([gamma(E.digits(sum(qmat[e][j]*powers[e] for e in range(j,b+1)),n))
                      for j in range(b+1)])
    T={}
    for j in range(b+1):
        for i,f in enumerate(diffs([row[j] for row in qrows])):
            T[i,j]=f
    P,Q=109,113
    ref=gamma(E.digits(E.standard(P,Q),n))
    weights=[(comb(P-1,i)*comb(Q-1,j),f) for (i,j),f in T.items()]
    assert all(c==sum(w*f[k] for w,f in weights) for k,c in enumerate(ref))
    return T

def sign_at(f,m,k):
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
            if len(pts)==d-1: return pts
    return pts

E=Engine(3,2)
assert E.digits(E.standard(2,6),5)==[2348,66123,271665,271665,66123,2348]
newton(E)
print("forward contraction and Newton reconstruction validated on small star",flush=True)
E=Engine(36,37)
T=newton(E)
print("central star bidegree bound (36,37); Newton components",len(T),
      "grid seconds",round(monotonic()-start,1),flush=True)
for bits in (4,7,10):
    pts=separators(T,bits)
    print("mesh",bits,"common alternating interior signs",len(pts),
          "of 35, seconds",round(monotonic()-start,1),flush=True)
    if len(pts)==35:
        print("ALL positive integer p,q certified for (36,37); points -m*2^k",pts,flush=True)
        break
```
