```python
from math import comb, prod
from time import monotonic
try:
    from gmpy2 import mpz as bigint
except ImportError:
    bigint = int

start = monotonic()

def pack(cs,w):
    v=0
    for c in reversed(cs):
        v=(v<<w)+c
    return v

class Experiment:
    def __init__(self,a,b):
        self.a,self.b,self.n=a,b,a+b
        n=a+b
        atoms=n+110*(comb(a,2)+a*b)
        self.size=(n*(atoms.bit_length()+3)+64+7)//8
        self.W=8*self.size
        self.half=1<<(self.W-1)
        self.bias=[pack([self.half]*(i+1),self.W) for i in range(n+2)]
        self.bin=[[comb(i,j) for j in range(i+1)] for i in range(n+1)]
        self.tri=[[[comb(d-2*i,k-i) for i in range(k)]
                   for k in range(d//2+1)] for d in range(n+1)]
        self.prefix=self.prefixes()

    def digits(self,v,d):
        t=(int(v)+self.bias[d]).to_bytes((d+1)*self.size,'little')
        return [int.from_bytes(t[j:j+self.size],'little')-self.half
                for j in range(0,len(t),self.size)]

    def reflect(self,A,r):
        if not r: return 1
        z=self.digits(A,r)
        c,h=0,[]
        for i in range((r+1)//2):
            c+=z[r-i]-z[i]
            h.append(c)
        return pack(h+(h[-2::-1] if r%2 else h[::-1]),self.W)

    def pg(self,P,d):
        h=self.digits(P,d)
        v=[]
        for k,row in enumerate(self.tri[d]):
            v.append(h[k]-sum(c*y for c,y in zip(row,v)))
        return bigint(pack(v,self.W))

    def prefixes(self):
        # Before the first clique zero: k clique blocks survive, t named
        # independents have attached to them, and j named independents went
        # to zero. All other independents are untouched singleton blocks.
        a,b=self.a,self.b
        S=[[1]]
        for i in range(1,a+1):
            v=S[-1]+[0]
            S.append([k*v[k]+(v[k-1] if k else 0) for k in range(i+1)])
        saved={}
        targets=[[] for j in range(b+1)]
        for k in range(a,0,-1):
            weights=[[(i,c*k**(t-i)) for i,c in enumerate(self.bin[t][:-1])]
                     for t in range(b+1)]
            higher=[(S[i][k],saved[i]) for i in range(k+1,a+1)]
            H,W=[],[]
            for t in range(b+1):
                hs,combined,ws=[],[],[]
                for j in range(b-t+1):
                    d=a-k+t+j
                    above=sum(c*h[t][j] for c,h in higher)
                    within=sum(c*v for c,v in zip(self.bin[j][:-1],combined))
                    A=above+within+sum(c*W[i][j] for i,c in weights[t])
                    h=self.reflect(A,d+1) if d else 1
                    hs.append(h)
                    combined.append(h+above)
                    ws.append(h+above+within)
                    targets[j].append((k,b-j-t,a-k+t,
                                       self.pg(h,d)*self.bin[b-j][t]))
                H.append(hs)
                W.append(ws)
            saved[k]=H
        return targets

    def gain(self,g):
        a,b,n=self.a,self.b,self.n
        def C(z):
            out=[[1]]
            for i in range(1,a+1):
                v=out[-1]+[0]
                out.append([(z+g*k)*v[k]+(v[k-1] if k else 0)
                            for k in range(i+1)])
            return out
        F,N=C(1),C(0)
        def D(z):
            return [[[(l,c*(z+g*k)**(B-l)) for l,c in enumerate(self.bin[B][:-1])
                      if z+g*k] for B in range(b+1)] for k in range(a+1)]
        D0,D1=D(0),D(1)
        full,wide,source=[],[],[]
        for i in range(a+1):
            row,dw,gams=[],[],[]
            for B in range(b+1):
                inside=sum(c*row[l] for l,c in D1[i][B])
                A=inside+sum(c*r[B] for c,r in zip(F[i][:-1],wide))
                h=self.reflect(A,i+B)
                row.append(h)
                dw.append(h+inside)
                if i:
                    cross=sum((c-z)*r[B] for c,z,r in zip(F[i][:-1],N[i][:-1],wide))
                    gams.append(self.pg(self.reflect(cross,i+B),i+B-1))
            full.append(row)
            wide.append(dw)
            source.append(gams)
        # One forbidden isolated zero clique vertex. Two distinct such
        # vertices, or one plus an isolated zero independent vertex,
        # cannot both be witnessed by nested zero sets.
        cf=[]
        for k in range(a):
            cf.append([full[k][B]+sum(w*full[k][l] for l,w in D0[k][B])
                       for B in range(b+1)])
        wide=[]
        for i in range(a):
            row,dw=[],[]
            for B in range(b+1):
                inside=sum(c*row[l] for l,c in D0[i][B])
                A=inside+sum(c*r[B] for c,r in zip(N[i][:-1],wide))
                A-=sum(c*r[B] for c,r in zip(N[i],cf))
                val=self.reflect(A,i+B+1)
                row.append(val)
                dw.append(val+inside)
            wide.append(dw)
        slope=self.pg(row[b],n-1)
        powers=[bigint(g**i) for i in range(n+1)]
        jets=[]
        for terms in self.prefix:
            # Every gain exponent before the crossing telescopes to a-k+t.
            jets.append(sum(src*source[k][l]*powers[e] for k,l,e,src in terms))
        out={}
        for m in range(b+1):
            h=sum(c*z for c,z in zip(self.bin[m],jets))
            if m==b:
                assert h==self.pg(full[a][b],n-1)
            for u in (0,a):
                f=self.digits((-1)**n*(h+u*slope),(n-1)//2)
                mu=prod(1+g*i for i in range(a))*(1+g*a)**m*(g*a)**(b-m)
                mu-=u*prod(1+g*i for i in range(a-1))*(1+g*(a-1))**b
                assert all(x>0 for x in f) and f[0]==mu,(u,m,g)
                out[u,m]=f
        return out

def differences(rows):
    out=[]
    while rows:
        out.append(rows[0])
        rows=[[y-x for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    return out

def sgn(f,m,k):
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

points=[(16,-56),(29,-38),(21,-29),(21,-24),(27,-21),(18,-18),(31,-17),
        (21,-15),(24,-14),(23,-13),(20,-12),(17,-11),(26,-11),(19,-10),
        (27,-10),(19,-9),(25,-9),(16,-8),(21,-8),(27,-8),(17,-7),(22,-7),
        (28,-7),(18,-6),(23,-6),(28,-6),(18,-5),(24,-5),(31,-5),(21,-4),
        (30,-4),(22,-3),(18,-2),(16,-1),(18,0)]

def prove(a,b):
    E=Experiment(a,b)
    grid={}
    for g in range(2,a+b+2):
        at=E.gain(g)
        for key,f in at.items():
            grid.setdefault(key,[]).append(f)
        if g in (2,4,10,25,50,75):
            print("all independent markings",a,b,"through gain",g,
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>267:
            ok=sum(all(sgn(f,m,k)==(-1)**(j+1) for j,(m,k) in enumerate(points))
                   for f in at.values())
            print("last gain",g,"at both clique marking endpoints certified",
                  ok,"of",len(at),flush=True)
            return
    ref=E.gain(103)
    count=bad=0
    for key,rows in grid.items():
        fs=differences(rows)
        chk=[sum(comb(101,i)*f[j] for i,f in enumerate(fs))
             for j in range(len(fs[0]))]
        assert chk==ref[key]
        for f in fs:
            if not any(f): continue
            count+=1
            if (min(f[0],f[-1])<=0 or
                any(sgn(f,m,k)!=(-1)**(j+1) for j,(m,k) in enumerate(points))):
                bad+=1
    print("ALL-GAIN Newton components",count,"failing common sign table",bad,
          "split",a,b,"all numbers of omitted coordinates in both parts",
          "seconds",round(monotonic()-start,1),flush=True)

E=Experiment(2,2)
assert E.gain(2)[2,0]==[30,105]
print("small split prefix check matched; integer backend",bigint.__name__,flush=True)
prove(36,38)
```
