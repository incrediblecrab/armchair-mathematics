```python
from math import comb, prod
from time import monotonic
import ctypes as ct
from ctypes.util import find_library

start = monotonic()
lib = find_library("gmp")

if lib:
    gm = ct.CDLL(lib)
    vp, sz = ct.c_void_p, ct.c_size_t
    class Raw(ct.Structure):
        _fields_ = [("alloc",ct.c_int),("used",ct.c_int),("limbs",vp)]
    def bind(name, result, *args):
        f = getattr(gm,"__gmpz_"+name)
        f.restype, f.argtypes = result, args
        return f
    init = bind("init",None,vp)
    clear = bind("clear",None,vp)
    load = bind("import",None,vp,sz,ct.c_int,sz,ct.c_int,sz,vp)
    dump = bind("export",vp,vp,vp,ct.c_int,sz,ct.c_int,sz,vp)
    negate = bind("neg",None,vp,vp)
    addmul = bind("addmul",None,vp,vp,vp)
    class Big:
        __slots__ = ("raw","ptr")
        def __init__(self,x=0):
            self.raw=Raw()
            self.ptr=ct.addressof(self.raw)
            init(self.ptr)
            if x:
                data=abs(x).to_bytes((x.bit_length()+7)//8,"little")
                load(self.ptr,len(data),-1,1,0,0,data)
                if x<0: negate(self.ptr,self.ptr)
        def __del__(self):
            clear(self.ptr)
        def integer(self):
            if not self.raw.used: return 0
            buf=ct.create_string_buffer(abs(self.raw.used)*ct.sizeof(ct.c_ulong))
            dump(buf,None,-1,1,0,0,self.ptr)
            z=int.from_bytes(buf.raw,"little")
            return -z if self.raw.used<0 else z
    def dot(terms,src):
        acc=Big()
        p=acc.ptr
        for index,w in terms: addmul(p,w.ptr,src[index].ptr)
        return acc.integer()
else:
    Big=int
    def dot(terms,src): return sum(w*src[i] for i,w in terms)

def pack(v,w):
    z=0
    for c in reversed(v): z=(z<<w)+c
    return z

class Split:
    def __init__(self,a,b):
        self.a,self.b,self.n=a,b,a+b
        n=a+b
        self.size=(n*((n+110*(comb(a,2)+a*b)).bit_length()+3)+72+7)//8
        self.W=8*self.size
        self.half=1<<(self.W-1)
        self.bias=[pack([self.half]*(i+1),self.W) for i in range(n+2)]
        self.bin=[[comb(i,j) for j in range(i+1)] for i in range(n+1)]
        self.tri=[[[comb(d-2*i,k-i) for i in range(k)] for k in range(d//2+1)]
                  for d in range(n+1)]
        self.prefix=self.prefixes()

    def digits(self,v,d):
        S=self.size
        t=(v+self.bias[d]).to_bytes((d+1)*S,'little')
        return [int.from_bytes(t[j:j+S],'little')-self.half for j in range(0,len(t),S)]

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
        return pack(v,self.W)

    def prefixes(self):
        a,b=self.a,self.b
        S=[[1]]
        for i in range(1,a+1):
            v=S[-1]+[0]
            S.append([k*v[k]+(v[k-1] if k else 0) for k in range(i+1)])
        saved={}
        targets=[[] for _ in range(b+1)]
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
                    l=b-j-t
                    targets[j].append((k*(b+1)+l,Big(self.pg(h,d)*self.bin[b-j][t])))
                H.append(hs)
                W.append(ws)
            saved[k]=H
        return targets

    def gain(self,g):
        a,b,n=self.a,self.b,self.n
        def clique(z):
            C=[[1]]
            for i in range(1,a+1):
                v=C[-1]+[0]
                C.append([(z+g*k)*v[k]+(v[k-1] if k else 0) for k in range(i+1)])
            return C
        F,N=clique(1),clique(0)
        def independent(z):
            return [[[(l,c*(z+g*k)**(B-l)) for l,c in enumerate(self.bin[B][:-1])
                      if z+g*k] for B in range(b+1)] for k in range(a+1)]
        D0,D1=independent(0),independent(1)
        powers=[g**e for e in range(n+1)]
        full,wide,source=[],[],[None]*(b+1)
        for i in range(a+1):
            row,dw=[],[]
            fj,nj=F[i],N[i]
            crossed=[(f-z,r) for f,z,r in zip(fj,nj,wide) if f!=z]
            for B in range(b+1):
                inside=sum(c*row[l] for l,c in D1[i][B])
                A=inside+sum(c*r[B] for c,r in zip(fj,wide))
                h=self.reflect(A,i+B)
                row.append(h)
                dw.append(h+inside)
                if i:
                    cross=sum(c*r[B] for c,r in crossed)
                    v=self.pg(self.reflect(cross,i+B),i+B-1)
                    source.append(Big(v*powers[n-i-B]))
            full.append(row)
            wide.append(dw)
        cf=[[full[k][B]+sum(w*full[k][l] for l,w in D0[k][B]) for B in range(b+1)]
            for k in range(a)]
        wide=[]
        for i in range(a):
            row,dw=[],[]
            src=[(c,r) for c,r in zip(N[i],wide) if c]
            force=[(c,r) for c,r in zip(N[i],cf) if c]
            for B in range(b+1):
                inside=sum(c*row[l] for l,c in D0[i][B])
                A=inside+sum(c*r[B] for c,r in src)-sum(c*r[B] for c,r in force)
                h=self.reflect(A,i+B+1)
                row.append(h)
                dw.append(h+inside)
            wide.append(dw)
        slope=self.pg(row[b],n-1)*a
        jets=[]
        for j,terms in enumerate(self.prefix):
            v,rem=divmod(dot(terms,source),powers[j])
            assert rem==0
            jets.append(v)
        sign=(-1)**n
        out={}
        for m in range(b+1):
            h=sum(c*z for c,z in zip(self.bin[m],jets))
            if m==b: assert h==self.pg(full[a][b],n-1)
            mu=prod(1+g*i for i in range(a))*(1+g*a)**m*(g*a)**(b-m)
            loss=a*prod(1+g*i for i in range(a-1))*(1+g*(a-1))**b
            for u,raw,c0 in ((0,h,mu),(a,h+slope,mu-loss)):
                z=sign*raw
                assert (z+self.half)%(1<<self.W)-self.half==c0
                out[u,m]=z
        return out

pc=[(16,-56),(29,-38),(21,-29),(21,-24),(27,-21),(18,-18),(31,-17),
    (21,-15),(24,-14),(23,-13),(20,-12),(17,-11),(26,-11),(19,-10),
    (27,-10),(19,-9),(25,-9),(16,-8),(21,-8),(27,-8),(17,-7),(22,-7),
    (28,-7),(18,-6),(23,-6),(28,-6),(18,-5),(24,-5),(31,-5),(21,-4),
    (30,-4),(22,-3),(18,-2),(16,-1),(18,0)]
ps=[(16,-75),(23,-46),(24,-34),(19,-27),(22,-23),(22,-20),(25,-18),
    (20,-16),(26,-15),(28,-14),(26,-13),(23,-12),(19,-11),(28,-11),
    (21,-10),(29,-10),(20,-9),(27,-9),(18,-8),(23,-8),(29,-8),(19,-7),
    (24,-7),(30,-7),(19,-6),(25,-6),(16,-5),(21,-5),(28,-5),(19,-4),
    (27,-4),(20,-3),(16,-2),(29,-2),(17,0)]

def signs(f,pts):
    if min(f[0],f[-1])<=0: return False
    need=-1
    for m,k in pts:
        if k<0:
            v,sh=f[-1],0
            for c in reversed(f[:-1]):
                sh-=k
                v=-m*v+(c<<sh)
        else:
            t=-(m<<k)
            v=0
            for c in reversed(f): v=v*t+c
        if need*v<=0: return False
        need=-need
    return True

def experiment(a,b,pts):
    E=Split(a,b)
    grid={}
    for g in range(2,76):
        at=E.gain(g)
        for key,z in at.items():
            grid.setdefault(key,[]).append(z)
        if g in (2,10,40,75):
            print("split",a,b,"through g",g,"seconds",round(monotonic()-start,1),flush=True)
        if g<75 and monotonic()-start>271:
            bad=sum(not signs(E.digits(z,36),pts) for zs in grid.values() for z in zs)
            print("finite-grid endpoint failures",bad,"of",len(at)*(g-1),
                  "gains 2..",g,"all markings by clique affinity if zero",flush=True)
            return False
    ref=E.gain(103)
    count=bad=0
    for key,rows in grid.items():
        new=[]
        while rows:
            new.append(rows[0])
            rows=[y-x for x,y in zip(rows,rows[1:])]
        assert sum(comb(101,i)*z for i,z in enumerate(new))==ref[key]
        for z in new:
            if z:
                count+=1
                if not signs(E.digits(z,36),pts): bad+=1
    print("ALL g>=2; ALL markings in both parts",a,b,"Newton components",count,
          "common-separator failures",bad,"seconds",round(monotonic()-start,1),flush=True)
    return True

small=Split(2,2)
assert small.digits(small.gain(2)[2,0],1)==[30,105]
print("exact integer backend",lib or "Python",flush=True)
order=[(36,38,pc),(3,71,ps)] if lib else [(3,71,ps),(36,38,pc)]
for a,b,pts in order:
    if monotonic()-start>257 or not experiment(a,b,pts): break
```
