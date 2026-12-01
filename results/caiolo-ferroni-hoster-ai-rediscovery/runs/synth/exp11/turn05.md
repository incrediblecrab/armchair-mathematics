```python
from math import comb, prod
from time import monotonic

start = monotonic()

def pack(cs, W):
    v = 0
    for c in reversed(cs):
        v = (v << W) + c
    return v

def gamma(h):
    n = len(h)-1
    out = []
    for k in range(n//2+1):
        out.append(h[k]-sum(c*comb(n-2*i,k-i) for i,c in enumerate(out)))
    return out

class Split:
    def __init__(self,a,b,g):
        self.a,self.b,self.g = a,b,g
        n = a+b
        self.size = (n*((n+g*(comb(a,2)+a*b)).bit_length()+4)+48+7)//8
        self.W = 8*self.size
        self.half = 1 << (self.W-1)
        self.bias = [pack([self.half]*(i+1),self.W) for i in range(n+1)]
        def rows(z):
            C = [[1]]
            for i in range(1,a+1):
                prev = C[-1]+[0]
                C.append([(z+g*k)*prev[k]+(prev[k-1] if k else 0)
                          for k in range(i+1)])
            return C
        N,F = rows(0),rows(1)
        self.D = {z:[[[(l,comb(B,l)*(z+g*k)**(B-l)) for l in range(B) if z+g*k]
                       for B in range(b+1)] for k in range(a+1)] for z in (0,1)}
        full,wfull = self.sector(a,b,0,F,1)
        self.full = full[a][b]
        def transform(C,z,A,B):
            wide = wfull if z else [[full[k][i]+sum(w*full[k][l] for l,w in self.D[z][k][i])
                                    for i in range(B+1)] for k in range(A+1)]
            return [[sum(c*wide[k][i] for k,c in enumerate(C[j]) if c)
                     for i in range(B+1)] for j in range(A+1)]
        zero = [[x-y for x,y in zip(f,t)] for f,t in zip(F,N)]
        force = transform(zero,1,a,b)
        # No independent coordinates: before the first clique zero, independent
        # vertices can only survive or join a nonzero clique block.
        none,_ = self.sector(a,b,0,N,0,force)
        self.none = none[a][b]
        # Distinct omitted clique vertices cannot both be isolated in the
        # nested zero sets of one flag. Nor can an isolated clique vertex
        # and an isolated independent vertex both occur in such zero sets.
        cf = transform(N,0,a-1,b)
        delta,_ = self.sector(a-1,b,1,N,0,[[-v for v in row] for row in cf])
        self.cjet = delta[a-1][b]
        if b==2:
            ff = transform(N,1,a,b-1)
            df,_ = self.sector(a,b-1,1,N,1,[[-v for v in row] for row in ff])
            self.one = self.full+df[a][b-1]

    def digits(self,v,d):
        q = (v+self.bias[d]).to_bytes((d+1)*self.size,'little')
        return [int.from_bytes(q[i:i+self.size],'little')-self.half
                for i in range(0,len(q),self.size)]

    def reflect(self,A,r):
        if not r: return 1
        z = self.digits(A,r)
        c,h = 0,[]
        for i in range((r+1)//2):
            c += z[r-i]-z[i]
            h.append(c)
        return pack(h+(h[-2::-1] if r%2 else h[::-1]),self.W)

    def sector(self,a,b,extra,C,z,force=None):
        vals,wide = [],[]
        for i in range(a+1):
            row,dw = [],[]
            sources = [(wide[k],w) for k,w in enumerate(C[i][:-1]) if w]
            for B in range(b+1):
                inside = sum(w*row[l] for l,w in self.D[z][i][B])
                A = inside+sum(w*v[B] for v,w in sources)
                h = self.reflect(A+(force[i][B] if force else 0),i+B+extra)
                row.append(h)
                dw.append(h+inside)
            vals.append(row)
            wide.append(dw)
        return vals,wide

    def H(self,u,v):
        a,b,g = self.a,self.b,self.g
        f = self.full if not v else self.none if v==b else self.one
        h = self.digits((-1)**(a+b)*(f+u*self.cjet),a+b-1)
        mu = prod(1+g*i for i in range(a))*(1+g*a)**(b-v)*(g*a)**v
        mu -= u*prod(1+g*i for i in range(a-1))*(1+g*(a-1))**b
        assert h==h[::-1] and h[0]==mu and min(h)>0
        return h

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

def sep(fs):
    if not all(f[0]>0 and f[-1]>0 for f in fs):
        return []
    fs=[fs[0],fs[-1]]+fs[1:-1]
    d=len(fs[0])-1
    for bits in (4,7,10):
        pts=[]
        need=-1
        for j in range(-95,11):
            for m in range(1<<bits,2<<bits):
                k=j-bits
                if any(sign_at(f,m,k)!=need for f in fs): continue
                pts.append((m,k))
                need=-need
                if len(pts)==d-1: return pts
    return pts

def diffs(rows):
    out=[]
    while rows:
        out.append(rows[0])
        rows=[[y-x for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    return out

def prove(a,b):
    # A full flag of contractions must send at least one vertex to zero.
    # The g-exponent counts within-block merges, so is <= total ranks lost
    # minus the number of zero vertices consumed, hence <= a+b-1.
    deg=a+b-1
    vs=[0,b] if b!=2 else [0,1,2]
    grid={(u,v):[] for u in (0,a) for v in vs}
    for g in range(2,deg+3):
        E=Split(a,b,g)
        for key in grid: grid[key].append(gamma(E.H(*key)))
        if g in (16,48,deg+2):
            print("interpolation",a,b,"through g",g,"seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>271: return False
    Q=103
    ref=Split(a,b,Q)
    T={key:diffs(rows) for key,rows in grid.items()}
    for key,fs in T.items():
        expect=gamma(ref.H(*key))
        assert expect==[sum(comb(Q-2,i)*f[j] for i,f in enumerate(fs))
                        for j in range(len(expect))]
    allfs=[f for fs in T.values() for f in fs if any(f)]
    pts=sep(allfs)
    if len(pts)==(deg//2)-1:
        print("ALL g>=2, ALL omitted clique counts 0..",a,"omitted independent counts",vs,
              "certified; Newton gamma components",len(allfs),"common points -m*2^k",pts,flush=True)
    else:
        print("joint mesh only",len(pts),"of",deg//2-1,flush=True)
        for v in vs:
            fs=[f for u in (0,a) for f in T[u,v] if any(f)]
            p=sep(fs)
            print("per-v all-gain common separators",a,b,v,len(p),flush=True)
    return True

E=Split(2,2,2)
assert E.H(2,2)==[30,195,195,30]
for a,b in ((72,2),(3,71),(36,38)):
    if not prove(a,b): break
```

